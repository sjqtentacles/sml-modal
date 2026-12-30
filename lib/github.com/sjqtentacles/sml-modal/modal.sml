(*  modal.sml — propositional modal logic over K / T / S4 / S5.

    Two independent validity engines that must agree:
      - Engine A: prefixed analytic tableau (Fitting-style).
      - Engine B: finite Kripke model construction (finite model property).

    Pure and deterministic: no FFI, threads, clock, or randomness.  All exposed
    collections are sorted and de-duplicated for byte-identical output across
    MLton and Poly/ML.
*)

structure Modal :> MODAL =
struct

  datatype form =
      Var of string
    | Not of form
    | And of form * form
    | Or  of form * form
    | Imp of form * form
    | Iff of form * form
    | Box of form
    | Dia of form
    | Top
    | Bot

  datatype frame = K | T | S4 | S5

  exception Parse of string
  exception Disagree of string

  (* ================================================================== sorting *)
  fun sortDedup compare xs =
    let
      fun merge ([], ys) = ys
        | merge (xs, []) = xs
        | merge (x :: xs, y :: ys) =
            (case compare (x, y) of
               LESS    => x :: merge (xs, y :: ys)
             | GREATER => y :: merge (x :: xs, ys)
             | EQUAL   => x :: merge (xs, ys))   (* drop the duplicate *)
      fun split [] = ([], [])
        | split [x] = ([x], [])
        | split (x :: y :: rest) =
            let val (a, b) = split rest in (x :: a, y :: b) end
      fun msort [] = []
        | msort [x] = [x]
        | msort xs =
            let val (a, b) = split xs
            in merge (msort a, msort b) end
      val sorted = msort xs
      fun dedup [] = []
        | dedup [x] = [x]
        | dedup (x :: y :: rest) =
            if compare (x, y) = EQUAL then dedup (y :: rest) else x :: dedup (y :: rest)
    in dedup sorted end

  (* ================================================================== vars / size *)
  fun vars f =
    let
      fun go (Var x)     acc = x :: acc
        | go (Not p)     acc = go p acc
        | go (And (p,q)) acc = go p (go q acc)
        | go (Or  (p,q)) acc = go p (go q acc)
        | go (Imp (p,q)) acc = go p (go q acc)
        | go (Iff (p,q)) acc = go p (go q acc)
        | go (Box p)     acc = go p acc
        | go (Dia p)     acc = go p acc
        | go Top         acc = acc
        | go Bot         acc = acc
    in sortDedup String.compare (go f []) end

  (* number of distinct subformulas *)
  fun size f =
    let
      (* collect subformulas as pretty strings into a sorted-unique count via list *)
      fun subs (Var x)     acc = (Var x) :: acc
        | subs (Not p)     acc = (Not p) :: subs p acc
        | subs (And (p,q)) acc = (And (p,q)) :: subs p (subs q acc)
        | subs (Or  (p,q)) acc = (Or  (p,q)) :: subs p (subs q acc)
        | subs (Imp (p,q)) acc = (Imp (p,q)) :: subs p (subs q acc)
        | subs (Iff (p,q)) acc = (Iff (p,q)) :: subs p (subs q acc)
        | subs (Box p)     acc = (Box p) :: subs p acc
        | subs (Dia p)     acc = (Dia p) :: subs p acc
        | subs Top         acc = Top :: acc
        | subs Bot         acc = Bot :: acc
      val all = subs f []
      (* count distinct by structural equality *)
      fun member x [] = false
        | member x (y :: ys) = (x = y) orelse member x ys
      fun distinct [] seen = seen
        | distinct (x :: xs) seen =
            if member x seen then distinct xs seen else distinct xs (x :: seen)
    in length (distinct all []) end

  (* ================================================================== tokenizer *)
  datatype tok =
      TVar of string
    | TNot | TAnd | TOr | TImp | TIff
    | TBox | TDia | TTop | TBot
    | TLP | TRP

  fun isIdentStart c = Char.isAlpha c orelse c = #"_"
  fun isIdentChar  c = Char.isAlphaNum c orelse c = #"_"

  fun tokenize s =
    let
      val n = String.size s
      fun peek i = if i < n then SOME (String.sub (s, i)) else NONE
      fun lexIdent i j =
        if j < n andalso isIdentChar (String.sub (s, j))
        then lexIdent i (j + 1)
        else (String.substring (s, i, j - i), j)
      fun go i acc =
        if i >= n then List.rev acc
        else
          let val c = String.sub (s, i) in
            if Char.isSpace c then go (i + 1) acc
            else if c = #"(" then go (i + 1) (TLP :: acc)
            else if c = #")" then go (i + 1) (TRP :: acc)
            else if c = #"~" then go (i + 1) (TNot :: acc)
            else if c = #"&" then go (i + 1) (TAnd :: acc)
            else if c = #"|" then go (i + 1) (TOr :: acc)
            else if c = #"[" then
              (case peek (i + 1) of
                 SOME #"]" => go (i + 2) (TBox :: acc)
               | _ => raise Parse "expected ']' after '['")
            else if c = #"<" then
              (case peek (i + 1) of
                 SOME #">" => go (i + 2) (TDia :: acc)
               | SOME #"-" =>
                   (case peek (i + 2) of
                      SOME #">" => go (i + 3) (TIff :: acc)  (* <-> *)
                    | _ => raise Parse "expected '>' in '<->'")
               | _ => raise Parse "unexpected '<'")
            else if c = #"-" then
              (case peek (i + 1) of
                 SOME #">" => go (i + 2) (TImp :: acc)
               | _ => raise Parse "expected '>' after '-'")
            else if isIdentStart c then
              let val (name, j) = lexIdent i i in
                case name of
                  "true"  => go j (TTop :: acc)
                | "false" => go j (TBot :: acc)
                | "box"   => go j (TBox :: acc)
                | "dia"   => go j (TDia :: acc)
                | _       => go j (TVar name :: acc)
              end
            else raise Parse ("unexpected character: " ^ String.str c)
          end
    in go 0 [] end

  (* ================================================================== parser *)
  (* Grammar (loosest to tightest):
       iff   ::= imp ('<->' imp)*           right-assoc
       imp   ::= orE ('->' imp)?            right-assoc
       orE   ::= andE ('|' andE)*           left-assoc
       andE  ::= unary ('&' unary)*         left-assoc
       unary ::= '~' unary | '[]' unary | '<>' unary | atom
       atom  ::= var | true | false | '(' iff ')'                       *)
  fun parse s =
    let
      val toks = tokenize s
      fun expected what = raise Parse ("expected " ^ what)

      fun parseIff ts =
        let val (lhs, ts1) = parseImp ts in
          case ts1 of
            TIff :: rest =>
              let val (rhs, ts2) = parseIff rest in (Iff (lhs, rhs), ts2) end
          | _ => (lhs, ts1)
        end

      and parseImp ts =
        let val (lhs, ts1) = parseOr ts in
          case ts1 of
            TImp :: rest =>
              let val (rhs, ts2) = parseImp rest in (Imp (lhs, rhs), ts2) end
          | _ => (lhs, ts1)
        end

      and parseOr ts =
        let val (lhs, ts1) = parseAnd ts in
          orTail lhs ts1
        end
      and orTail lhs (TOr :: rest) =
            let val (rhs, ts2) = parseAnd rest in orTail (Or (lhs, rhs)) ts2 end
        | orTail lhs ts = (lhs, ts)

      and parseAnd ts =
        let val (lhs, ts1) = parseUnary ts in
          andTail lhs ts1
        end
      and andTail lhs (TAnd :: rest) =
            let val (rhs, ts2) = parseUnary rest in andTail (And (lhs, rhs)) ts2 end
        | andTail lhs ts = (lhs, ts)

      and parseUnary (TNot :: rest) =
            let val (p, ts) = parseUnary rest in (Not p, ts) end
        | parseUnary (TBox :: rest) =
            let val (p, ts) = parseUnary rest in (Box p, ts) end
        | parseUnary (TDia :: rest) =
            let val (p, ts) = parseUnary rest in (Dia p, ts) end
        | parseUnary ts = parseAtom ts

      and parseAtom (TVar x :: rest) = (Var x, rest)
        | parseAtom (TTop :: rest)   = (Top, rest)
        | parseAtom (TBot :: rest)   = (Bot, rest)
        | parseAtom (TLP :: rest) =
            let val (p, ts) = parseIff rest in
              case ts of
                TRP :: rest' => (p, rest')
              | _ => expected "')'"
            end
        | parseAtom _ = expected "an atom"

      val (result, leftover) = parseIff toks
    in
      case leftover of
        [] => result
      | _  => raise Parse "trailing input"
    end

  (* ================================================================== pretty *)
  (* Precedence levels: 0 iff, 1 imp, 2 or, 3 and, 4 unary/atom.
     Parenthesize a child when its precedence is lower than the context, with
     associativity-aware rules so that parse(pretty f) = f modulo redundant parens. *)
  fun pretty f =
    let
      fun prec (Iff _) = 0
        | prec (Imp _) = 1
        | prec (Or  _) = 2
        | prec (And _) = 3
        | prec _       = 4
      (* render f at minimum-precedence `ctx`; paren if prec f < ctx *)
      fun go ctx f =
        let val s = raw f
        in if prec f < ctx then "(" ^ s ^ ")" else s end
      and raw (Var x) = x
        | raw Top = "true"
        | raw Bot = "false"
        | raw (Not p) = "~" ^ go 4 p
        | raw (Box p) = "[]" ^ go 4 p
        | raw (Dia p) = "<>" ^ go 4 p
        | raw (And (a,b)) = go 3 a ^ " & " ^ go 4 b   (* left-assoc: right child tighter *)
        | raw (Or  (a,b)) = go 2 a ^ " | " ^ go 3 b
        | raw (Imp (a,b)) = go 2 a ^ " -> " ^ go 1 b  (* right-assoc: left child tighter *)
        | raw (Iff (a,b)) = go 1 a ^ " <-> " ^ go 0 b
    in go 0 f end

  (* ================================================================== model *)
  type model = { worlds : int, access : (int * int) list,
                 val_ : int * string -> bool }

  fun force (M : model) w f =
    let
      val { worlds = _, access, val_ } = M
      fun succs v = List.foldr (fn ((a,b),acc) => if a = v then b :: acc else acc) [] access
      fun ev w f =
        case f of
          Var x => val_ (w, x)
        | Top => true
        | Bot => false
        | Not p => not (ev w p)
        | And (p,q) => ev w p andalso ev w q
        | Or  (p,q) => ev w p orelse ev w q
        | Imp (p,q) => (not (ev w p)) orelse ev w q
        | Iff (p,q) => ev w p = ev w q
        | Box p => List.all (fn w' => ev w' p) (succs w)
        | Dia p => List.exists (fn w' => ev w' p) (succs w)
    in ev w f end

  (* ================================================================== frameSatisfies *)
  fun frameSatisfies fr (M : model) =
    let
      val { worlds = n, access, ... } = M
      fun rel a b = List.exists (fn (x,y) => x = a andalso y = b) access
      val ws = List.tabulate (n, fn i => i)
      fun reflexive () = List.all (fn w => rel w w) ws
      fun transitive () =
        List.all (fn a => List.all (fn b => List.all (fn c =>
          (not (rel a b andalso rel b c)) orelse rel a c) ws) ws) ws
      fun symmetric () =
        List.all (fn a => List.all (fn b =>
          (not (rel a b)) orelse rel b a) ws) ws
    in
      case fr of
        K  => true
      | T  => reflexive ()
      | S4 => reflexive () andalso transitive ()
      | S5 => reflexive () andalso transitive () andalso symmetric ()
    end

  (* ================================================================== Engine B: validModels *)
  (* f is valid in a class iff no finite model of the class falsifies it (finite
     model property).  Every connective is read in terms of Not, And, Iff and
     Dia, and `sub` lists the distinct bodies of the Dias, inner ones first.
     What a world offers to the rest of a model is a set of such bodies, kept
     as a bit mask:

       x  the bodies a with Dia a true at the world
       y  the bodies true at the world itself

     and Dia a holds at a world iff a is in the y of some world it sees, so x is
     the union of those y.  All sets that occur in some model are built up:

       K, T  trees (reflexive ones in T), one level at a time: successors may
             contribute any union of y sets found so far.  A formula of modal
             depth d cannot see past d steps, so d levels suffice.
       S5    one cluster of worlds that all see each other and share x.
       S4    clusters above any union of the x sets of clusters found so far,
             until nothing new turns up.

     The number of sets is at most 2^(Dias), and usually far smaller. *)

  datatype core =
      CTop
    | CVar of IntInf.int            (* mask of the variable *)
    | CNot of core
    | CAnd of core * core
    | CIff of core * core
    | CDia of IntInf.int            (* mask of the body *)

  fun validModels fr f =
    let
      val none : IntInf.int = 0
      fun has (set, bit) = IntInf.andb (set, bit) <> none
      fun numbered xs =
        #1 (List.foldl (fn (x, (acc, bit)) => ((x, bit) :: acc, 2 * bit))
                       ([], 1 : IntInf.int) xs)

      val ks = numbered (vars f)

      fun neg (CNot a) = a
        | neg a = CNot a
      (* translate, adding new Dia bodies to `sub` (newest first) *)
      fun core (g, sub) =
        let
          fun two (a, b, make) =
            let val (a, sub) = core (a, sub)
                val (b, sub) = core (b, sub)
            in (make (a, b), sub) end
          fun dia (a, sub) =
            case List.find (fn (b, _) => b = a) sub of
              SOME (_, bit) => (CDia bit, sub)
            | NONE =>
                let val bit = case sub of (_, b) :: _ => 2 * b | [] => 1
                in (CDia bit, (a, bit) :: sub) end
        in
          case g of
            Var x => (case List.find (fn (y, _) => x = y) ks of
                        SOME (_, bit) => CVar bit | NONE => CTop, sub)
          | Top => (CTop, sub)
          | Bot => (CNot CTop, sub)
          | Not a => let val (a, sub) = core (a, sub) in (neg a, sub) end
          | And (a,b) => two (a, b, CAnd)
          | Or (a,b)  => two (a, b, fn (a, b) => neg (CAnd (neg a, neg b)))
          | Imp (a,b) => two (a, b, fn (a, b) => neg (CAnd (a, neg b)))
          | Iff (a,b) => two (a, b, CIff)
          | Dia a => dia (core (a, sub))
          | Box a => let val (a, sub) = core (a, sub)
                         val (d, sub) = dia (neg a, sub)
                     in (neg d, sub) end
        end
      val (f', subRev) = core (f, [])
      val sub = List.rev subRev

      (* truth at a world with the true variables v and the Dia set x *)
      fun holds (v, x) g =
        case g of
          CTop => true
        | CVar bit => has (v, bit)
        | CNot a => not (holds (v, x) a)
        | CAnd (a,b) => holds (v, x) a andalso holds (v, x) b
        | CIff (a,b) => holds (v, x) a = holds (v, x) b
        | CDia bit => has (x, bit)

      (* x of a K or T world whose other successors contribute u *)
      fun diaSet reflexive (v, u) =
        if not reflexive then u
        else List.foldl (fn ((a, bit), x) =>
               if not (has (x, bit)) andalso holds (v, x) a
               then IntInf.orb (x, bit) else x) u sub
      fun falsifies reflexive u v = not (holds (v, diaSet reflexive (v, u)) f')

      (* does `pred` hold for some set of variables?  The empty one comes first. *)
      fun existsVal pred =
        let
          fun go ([], v) = pred v
            | go ((_, bit) :: rest, v) = go (rest, v) orelse go (rest, IntInf.orb (v, bit))
        in go (ks, none) end

      (* one-world models: a quick way out for many formulas that are not valid,
         and all there is to check for a formula without Box/Dia *)
      val falsifiedByOne =
        existsVal (falsifies true none)
        orelse (fr = K andalso not (null sub) andalso existsVal (falsifies false none))

      val sortSets = sortDedup IntInf.compare
      (* all unions of a set from `us` and any number of sets from `ys` *)
      fun unions (us, ys) =
        List.foldl (fn (y, us) =>
          sortSets (List.revAppend (List.map (fn u => IntInf.orb (u, y)) us, us))) us ys

      fun depth g =
        case g of
          Not a => depth a
        | And (a,b) => Int.max (depth a, depth b)
        | Or  (a,b) => Int.max (depth a, depth b)
        | Imp (a,b) => Int.max (depth a, depth b)
        | Iff (a,b) => Int.max (depth a, depth b)
        | Box a => 1 + depth a
        | Dia a => 1 + depth a
        | _ => 0

      fun allVals () =
        List.foldl (fn ((_, bit), vs) =>
          List.revAppend (List.map (fn v => IntInf.orb (v, bit)) vs, vs)) [none] ks

      (* K, T: us is what the successors of a world can contribute *)
      fun levels reflexive =
        let
          val vs = allVals ()
          fun trueHere v x =
            List.foldl (fn ((a, bit), y) =>
              if holds (v, x) a then IntInf.orb (y, bit) else y) none sub
          fun go (d, us) =
            not (List.exists (fn u => List.exists (falsifies reflexive u) vs) us)
            andalso
            (d = 0 orelse
             let
               val ys = List.foldl (fn (u, acc) =>
                          sortSets (List.revAppend
                            (List.map (fn v => trueHere v (diaSet reflexive (v, u))) vs,
                             acc))) [] us
               val us' = unions ([none], ys)
             in us' = us orelse go (d - 1, us') end)
        in go (depth f, [none]) end

      (* The clusters that see others contributing u: a list of their x, each
         with the variable sets of its worlds.  For each body in turn, either
         Dia a is false and the worlds with a leave, or it is true and one of
         the worlds with a, listed in `needs`, has to stay. *)
      fun clusters vs u =
        let
          fun go ([], x, ws, _, acc) = (x, ws) :: acc
            | go ((a, bit) :: rest, x, ws, needs, acc) =
                if has (u, bit) then go (rest, x, ws, needs, acc)
                else
                  let
                    fun here v = holds (v, x) a
                    val yes = List.filter here ws
                  in
                    if null yes then go (rest, x, ws, needs, acc)
                    else
                      let
                        val drop = List.filter (not o here)
                        val ws' = drop ws
                        val needs' = List.map drop needs
                        val acc = if null ws' orelse List.exists null needs' then acc
                                  else go (rest, x, ws', needs', acc)
                      in go (rest, IntInf.orb (x, bit), ws, yes :: needs, acc) end
                  end
        in go (sub, u, vs, [], []) end

      fun clusterOk (x, ws) = List.all (fn v => holds (v, x) f') ws

      (* S4: us is closed under union, `new` its members not yet used *)
      fun grow (vs, us, new) =
        let
          (* ws depends on x alone, so one cluster per x is enough *)
          val found = sortDedup (fn ((x, _), (y, _)) => IntInf.compare (x, y))
                                (List.concat (List.map (clusters vs) new))
        in
          List.all clusterOk found
          andalso
          let
            val us' = unions (us, List.map #1 found)
            fun minus (x :: xs, y :: ys) =
                  if x = y then minus (xs, ys) else x :: minus (xs, y :: ys)
              | minus (xs, _) = xs
            val new' = minus (us', us)
          in null new' orelse grow (vs, us', new') end
        end
    in
      not falsifiedByOne
      andalso (null sub orelse
               (case fr of
                  K  => levels false
                | T  => levels true
                | S5 => List.all clusterOk (clusters (allVals ()) none)
                | S4 => grow (allVals (), [none], [none])))
    end

  (* ================================================================== Engine A: validTableau *)
  (* Prefixed analytic tableau (Fitting-style).  To test validity of f, attempt
     to build a closed tableau for ~f; f is valid iff every branch closes.

     Prefixes are int lists; the root is [0]; a child of sigma is (k :: sigma)
     for a fresh k.  Edges record direct parent->child links created by pi
     rules.  The nu (necessity) rule applies a Box body to every prefix
     accessible from sigma under the class closure:
       K  : direct successors
       T  : self + direct successors
       S4 : self + all (transitive) descendants
       S5 : every prefix on the branch (equivalence)

     Every branch is finite, so there is no step limit.  A pi item fires only if
     no prefix accessible from it has its body yet, and only when no other rule
     applies.  In K and T modal depth drops from parent to child.  In S5 each
     body needs one prefix for the whole branch.  In S4 a Box is copied along
     with its body, so a prefix carries all that its ancestors require of its
     descendants; a prefix whose formulas all occur at one ancestor can then
     share that ancestor's successors, and makes none of its own. *)

  fun validTableau fr f =
    let
      fun prefixEq (a : int list, b : int list) = (a = b)
      fun itemEq ((s1,f1),(s2,f2)) = prefixEq (s1,s2) andalso f1 = f2
      fun hasItem items it = List.exists (fn x => itemEq (x, it)) items

      fun directSucc edges sigma =
        List.foldr (fn ((a,b),acc) => if prefixEq (a, sigma) then b :: acc else acc)
                   [] edges

      fun reachClosure edges sigma =
        let
          fun mem x xs = List.exists (fn y => prefixEq (x,y)) xs
          fun bfs [] seen = seen
            | bfs (x :: xs) seen =
                if mem x seen then bfs xs seen
                else bfs (directSucc edges x @ xs) (x :: seen)
        in bfs (directSucc edges sigma) [] end

      fun accessible prefixes edges sigma =
        case fr of
          K  => directSucc edges sigma
        | T  => sigma :: directSucc edges sigma
        | S4 => sigma :: reachClosure edges sigma
        | S5 => prefixes

      (* a branch closes if it contains (sg,Bot), (sg,~Top), or (sg,A)&(sg,~A) *)
      fun isClosed items =
        List.exists (fn (sg, ff) =>
          case ff of
            Bot => true
          | Not Top => true
          | _ =>
              let val target = (case ff of Not g => g | _ => Not ff)
              in hasItem items (sg, target) end)
          items

      (* alpha: deterministic conjunctive expansion -> list of new items *)
      fun alpha (sg, ff) =
        case ff of
          And (a,b)        => SOME [(sg,a),(sg,b)]
        | Not (Or (a,b))   => SOME [(sg,Not a),(sg,Not b)]
        | Not (Imp (a,b))  => SOME [(sg,a),(sg,Not b)]
        | Not (Not a)      => SOME [(sg,a)]
        | Iff (a,b)        => SOME [(sg, Imp(a,b)),(sg, Imp(b,a))]
        | _ => NONE

      (* beta: disjunctive branching -> list of alternative item-lists *)
      fun beta (sg, ff) =
        case ff of
          Or (a,b)        => SOME [[(sg,a)],[(sg,b)]]
        | Imp (a,b)       => SOME [[(sg,Not a)],[(sg,b)]]
        | Not (And (a,b)) => SOME [[(sg,Not a)],[(sg,Not b)]]
        | Not (Iff (a,b)) => SOME [[(sg,a),(sg,Not b)],[(sg,Not a),(sg,b)]]
        | _ => NONE

      fun piBody ff =
        case ff of Dia a => SOME a | Not (Box a) => SOME (Not a) | _ => NONE
      fun nuBody ff =
        case ff of Box a => SOME a | Not (Dia a) => SOME (Not a) | _ => NONE

      (* Saturate all non-branching rules (alpha, nu) to a fixpoint, returning
         the augmented items. *)
      fun saturate (items, edges, prefixes) =
        let
          (* one alpha step that adds something new *)
          fun alphaStep [] = NONE
            | alphaStep (it :: rest) =
                (case alpha it of
                   SOME news =>
                     let val fresh = List.filter (fn nw => not (hasItem items nw)) news
                     in if null fresh then alphaStep rest else SOME fresh end
                 | NONE => alphaStep rest)
          (* nu: apply every necessity to every accessible prefix *)
          fun nuNew () =
            List.foldr (fn ((sg,ff), acc) =>
              case nuBody ff of
                NONE => acc
              | SOME body =>
                  let
                    val taus = accessible prefixes edges sg
                    fun add (nw, a) =
                      if hasItem items nw orelse hasItem a nw then a else nw :: a
                  in List.foldr (fn (tau, a) =>
                       let val a = add ((tau, body), a)
                       in if fr = S4 then add ((tau, ff), a) else a end)
                       acc taus
                  end)
              [] items
        in
          case alphaStep items of
            SOME fresh => saturate (fresh @ items, edges, prefixes)
          | NONE =>
            let val nn = nuNew ()
            in
              if not (null nn)
              then saturate (nn @ items, edges, prefixes)
              else items
            end
        end

      (* S4 only: do all formulas at sg occur at one of its ancestors? *)
      fun blocked items sg =
        let
          fun at p = List.mapPartial (fn (q, g) => if prefixEq (p, q) then SOME g else NONE) items
          val here = at sg
          fun covers p =
            let val there = at p
            in List.all (fn g => List.exists (fn h => g = h) there) here end
          fun up [] = false
            | up (_ :: p) = not (null p) andalso (covers p orelse up p)
        in up sg end

      (* fire the oldest pi item that still needs a successor *)
      fun firePi (items, edges, prefixes, counter) =
        let
          fun needed (sg, body) =
            not (List.exists (fn tau => hasItem items (tau, body))
                             (accessible prefixes edges sg))
            andalso not (fr = S4 andalso blocked items sg)
          fun findPi [] = NONE
            | findPi ((sg,ff) :: rest) =
                (case piBody ff of
                   SOME body => if needed (sg, body) then SOME (sg, body) else findPi rest
                 | NONE => findPi rest)
        in
          case findPi (List.rev items) of
            NONE => NONE
          | SOME (sg, body) =>
              let val child = counter :: sg
              in SOME ((child, body) :: items, (sg, child) :: edges,
                       child :: prefixes, counter + 1) end
        end

      (* main loop on a single branch *)
      fun loop (items, edges, prefixes, counter) =
        if isClosed items then true
        else
          let val items = saturate (items, edges, prefixes)
          in
            if isClosed items then true
            else
              (* branch on the first beta whose alternatives are not yet present *)
              let
                fun findBeta [] = NONE
                  | findBeta (it :: rest) =
                      (case beta it of
                         SOME branches =>
                           let val satisfied =
                                 List.exists (fn br =>
                                   List.all (fn nw => hasItem items nw) br) branches
                           in if satisfied then findBeta rest else SOME branches end
                       | NONE => findBeta rest)
              in
                case findBeta items of
                  SOME branches =>
                    List.all (fn br =>
                      loop (br @ items, edges, prefixes, counter))
                      branches
                | NONE =>
                  (* no alpha/nu/beta progress: try a pi (creates a world) *)
                  case firePi (items, edges, prefixes, counter) of
                    SOME st => loop st
                  | NONE => false   (* saturated open branch: f is not valid *)
              end
          end

      val root : int list = [0]
    in
      loop ([(root, Not f)], [], [root], 1)
    end

  (* ================================================================== combined *)
  fun isValid fr f =
    let
      val a = validTableau fr f
      val b = validModels fr f
    in
      if a = b then a
      else raise Disagree ("tableau=" ^ Bool.toString a ^ " models=" ^ Bool.toString b
                           ^ " on " ^ pretty f)
    end

  fun isSatisfiable fr f = not (isValid fr (Not f))

  (* ================================================================== Reading *)
  structure Reading =
  struct
    fun knows p     = Box p
    fun possible p  = Dia p
    fun ought p     = Box p
    fun permitted p = Dia p
  end

end
