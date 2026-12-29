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
  fun sortDedupStr xs =
    let
      fun merge ([], ys) = ys
        | merge (xs, []) = xs
        | merge (x :: xs, y :: ys) =
            (case String.compare (x, y) of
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
            if x = y then dedup (y :: rest) else x :: dedup (y :: rest)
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
    in sortDedupStr (go f []) end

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
  (* A formula f is valid in a class iff no model of that class falsifies it at
     some world.  By the finite-model property (filtration) it is enough to look
     at models whose worlds differ in the truth of a subformula of f, and all of
     those are part of one largest model, which is built here:

       - a candidate world is an assignment of true/false to the variables of f
         and to its distinct Box/Dia subformulas;
       - s sees t whenever the class and the modal formulas at s allow it;
       - worlds with a true Dia (or false Box) and no visible witness for it are
         removed until none is left to remove.

     f is valid iff every remaining world makes it true.  There are 2^(vars +
     modal subformulas) candidates, so this is for small formulas. *)

  (* distinct Box/Dia subformulas *)
  fun modals f =
    let
      fun add (g, acc) = if List.exists (fn h => h = g) acc then acc else g :: acc
      fun go g acc =
        case g of
          Var _ => acc
        | Top => acc
        | Bot => acc
        | Not p => go p acc
        | And (p,q) => go q (go p acc)
        | Or  (p,q) => go q (go p acc)
        | Imp (p,q) => go q (go p acc)
        | Iff (p,q) => go q (go p acc)
        | Box p => add (g, go p acc)
        | Dia p => add (g, go p acc)
    in List.rev (go f []) end

  (* does `pred` hold for some bool list of length n?  All-false comes first. *)
  fun existsBits n pred =
    let
      fun go 0 bits = pred bits
        | go i bits = go (i - 1) (false :: bits) orelse go (i - 1) (true :: bits)
    in go n [] end

  fun validModels fr f =
    let
      val ks = vars f
      val k  = length ks
      val ms = modals f

      (* one-world models: a quick way out for many formulas that are not valid,
         and all there is to check for a formula without Box/Dia *)
      fun oneWorld access =
        existsBits k (fn bits =>
          let
            val tbl = ListPair.zip (ks, bits)
            fun v (_, x) = List.exists (fn (y, b) => x = y andalso b) tbl
          in not (force { worlds = 1, access = access, val_ = v } 0 f) end)
      val falsifiedByOne =
        oneWorld [(0, 0)] orelse (fr = K andalso not (null ms) andalso oneWorld [])

      (* a world, reduced to what matters to the others and to f: the truth of
         each modal subformula, of each one's body, and of f *)
      fun world mbits vbits =
        let
          val mt = ListPair.zip (ms, mbits)
          val vt = ListPair.zip (ks, vbits)
          fun ev g =
            case g of
              Var x => List.exists (fn (y, b) => x = y andalso b) vt
            | Top => true
            | Bot => false
            | Not p => not (ev p)
            | And (p,q) => ev p andalso ev q
            | Or  (p,q) => ev p orelse ev q
            | Imp (p,q) => not (ev p) orelse ev q
            | Iff (p,q) => ev p = ev q
            | _ => List.exists (fn (h, b) => b andalso g = h) mt
          fun body (Box p) = ev p
            | body (Dia p) = ev p
            | body _ = false
        in (mbits, List.map body ms, ev f) end

      (* a check for every modal subformula: is it a Box, its truth at s, and
         its truth and its body's truth at t *)
      fun allModals ok (sm, tm, tb) =
        let
          fun go (m :: ms, a :: sm, b :: tm, c :: tb) =
                ok (case m of Box _ => true | _ => false, a, b, c)
                andalso go (ms, sm, tm, tb)
            | go _ = true
        in go (ms, sm, tm, tb) end

      fun sees ((sm, _, _), (tm, tb, _)) =
        allModals (fn (isBox, a, _, c) => if isBox then not a orelse c
                                          else not c orelse a) (sm, tm, tb)
        andalso
        (case fr of
           K  => true
         | T  => true
         | S4 => allModals (fn (isBox, a, b, _) => if isBox then not a orelse b
                                                   else not b orelse a) (sm, tm, tb)
         | S5 => sm = tm)

      fun candidates () =
        let
          val found = ref []
          fun note w =
            if (fr = K orelse sees (w, w))
               andalso not (List.exists (fn x => x = w) (!found))
            then found := w :: !found else ()
          val _ = existsBits (length ms) (fn mbits =>
                    existsBits k (fn vbits => (note (world mbits vbits); false)))
        in !found end

      fun prune ws =
        let
          fun witnessed (s as (sm, _, _)) =
            let
              val seen = List.filter (fn t => sees (s, t)) ws
              fun go (m :: ms, a :: sm, i) =
                    (case m of
                       Box _ => a orelse
                                List.exists (fn (_, tb, _) => not (List.nth (tb, i))) seen
                     | _ => not a orelse
                            List.exists (fn (_, tb, _) => List.nth (tb, i)) seen)
                    andalso go (ms, sm, i + 1)
                | go _ = true
            in go (ms, sm, 0) end
          val kept = List.filter witnessed ws
        in if length kept = length ws then ws else prune kept end
    in
      not falsifiedByOne
      andalso (null ms orelse List.all (fn (_, _, t) => t) (prune (candidates ())))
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
