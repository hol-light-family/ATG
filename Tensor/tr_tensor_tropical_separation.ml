(* ========================================================================= *)
(* Tropical prices on a commutative monoid with a join (a semilattice in     *)
(* which multiplication distributes over joins): compatible preorders,       *)
(* prices (monotone, multiplicative to additive, joins to max), power units, *)
(* the catalytic preorder, extension to a cancellative total preorder        *)
(* avoiding forbidden comparisons (Zorn), normalization in a total preorder, *)
(* the tropical comparison principle                                         *)
(* (TR_TENSOR_TROPICAL_COMPATIBLE_ITERATES) and the price extension          *)
(* principles (TR_TENSOR_TROPICAL_COMPATIBLE_EXTEND,                         *)
(* _COMPATIBLE_EXTEND_IMAGE, _COMPATIBLE_EXTEND_MOVE).                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The monoid with its join is a carrier M:A->bool with operations, passed *)
(*   as one tuple (M,e,mul,jn); the predicate tr_tensor_tropical_structure   *)
(*   says that M contains e and is closed under mul and jn (the join), that  *)
(*   mul is commutative, associative with unit e, and that jn is idempotent, *)
(*   commutative and associative on M (the names one and sup are constants   *)
(*   of the tree). The order is: x <= y iff jn x y = y. That mul             *)
(*   distributes over jn is tr_tensor_tropical_sup_distrib, which includes   *)
(*   the structure axioms. All quantifiers range over M; a function          *)
(*   v:A->real (a price) only matters on M, and a relation R only between    *)
(*   elements of M.                                                          *)
(* - x ^ n is tr_tensor_tropical_pow (M,e,mul,jn) x n (the step is           *)
(*   x ^ (n + 1) = x ^ n x); a finite product over a finite set is           *)
(*   tr_tensor_tropical_prod (an ITSET guarded by membership in M).          *)
(* - tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u includes u IN M.      *)
(* - Inclusions of relations (pointwise implication) are stated on elements  *)
(*   of M.                                                                   *)
(* - tr_tensor_tropical_constraints (M,e,mul,jn) L U and                     *)
(*   tr_tensor_tropical_consistent (M,e,mul,jn) R L U: the assignments L     *)
(*   and bounds U are relations A->real->bool; conclusions about them are    *)
(*   stated for elements of M.                                               *)
(* - Compactness and closedness of sets of functions A->real use the product *)
(*   topology product_topology M (\x. euclideanreal), whose points are the   *)
(*   EXTENSIONAL functions on M.                                             *)
(* - The monoid homomorphisms f:B->A of                                      *)
(*   TR_TENSOR_TROPICAL_COMPATIBLE_EXTEND_IMAGE and _COMPATIBLE_EXTEND_MOVE  *)
(*   map the carrier M' into M and preserve the unit and mul (and jn in      *)
(*   _COMPATIBLE_EXTEND_IMAGE); the second structure is (M',e',mul',jn') on  *)
(*   a type B.                                                               *)
(* - tr_tensor_tropical_upper_join is an inductive relation with the         *)
(*   parameters M, jn, r.                                                    *)
(* Priority: prioritize_real, prices are real.                               *)
(* ========================================================================= *)
(* Pruned for this repository: 77 of the 85 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/metric.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Structures, powers, finite products.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_structure = new_definition
 `tr_tensor_tropical_structure (M:A->bool,e:A,mul:A->A->A,jn:A->A->A) <=>
        e IN M /\
        (!x y. x IN M /\ y IN M ==> mul x y IN M /\ jn x y IN M) /\
        (!x y. x IN M /\ y IN M ==> mul x y = mul y x) /\
        (!x y z. x IN M /\ y IN M /\ z IN M
                 ==> mul x (mul y z) = mul (mul x y) z) /\
        (!x. x IN M ==> mul e x = x) /\
        (!x. x IN M ==> jn x x = x) /\
        (!x y. x IN M /\ y IN M ==> jn x y = jn y x) /\
        (!x y z. x IN M /\ y IN M /\ z IN M
                 ==> jn x (jn y z) = jn (jn x y) z)`;;

let tr_tensor_tropical_sup_distrib = new_definition
 `tr_tensor_tropical_sup_distrib (M:A->bool,e:A,mul:A->A->A,jn:A->A->A) <=>
        tr_tensor_tropical_structure (M,e,mul,jn) /\
        !a b c. a IN M /\ b IN M /\ c IN M
                ==> mul (jn a b) c = jn (mul a c) (mul b c)`;;

let tr_tensor_tropical_pow = define
 `(!M e mul jn x.
        tr_tensor_tropical_pow (M:A->bool,e:A,mul:A->A->A,jn:A->A->A) x 0 =
        e) /\
  (!M e mul jn x n.
        tr_tensor_tropical_pow (M:A->bool,e:A,mul:A->A->A,jn:A->A->A) x
                               (SUC n) =
        mul (tr_tensor_tropical_pow (M,e,mul,jn) x n) x)`;;

let tr_tensor_tropical_prod = new_definition
 `tr_tensor_tropical_prod (M:A->bool,e:A,mul:A->A->A,jn:A->A->A) s
                          (f:B->A) =
        ITSET (\i a. if f i IN M /\ a IN M then mul (f i) a else a) s e`;;

let TR_TENSOR_TROPICAL_FACTS = prove
 (`!M e mul jn.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn)
        ==> e IN M /\
            (!x y. x IN M /\ y IN M ==> mul x y IN M) /\
            (!x y. x IN M /\ y IN M ==> jn x y IN M) /\
            (!x y. x IN M /\ y IN M ==> mul x y = mul y x) /\
            (!x y z. x IN M /\ y IN M /\ z IN M
                     ==> mul (mul x y) z = mul x (mul y z)) /\
            (!x y z. x IN M /\ y IN M /\ z IN M
                     ==> mul x (mul y z) = mul y (mul x z)) /\
            (!x. x IN M ==> mul e x = x) /\
            (!x. x IN M ==> mul x e = x) /\
            (!x. x IN M ==> jn x x = x) /\
            (!x y. x IN M /\ y IN M ==> jn x y = jn y x) /\
            (!x y z. x IN M /\ y IN M /\ z IN M
                     ==> jn (jn x y) z = jn x (jn y z)) /\
            (!x y z. x IN M /\ y IN M /\ z IN M
                     ==> jn x (jn y z) = jn y (jn x z)) /\
            (!x y. x IN M /\ y IN M ==> jn x (jn x y) = jn x y) /\
            (!x y. x IN M /\ y IN M ==> jn y (jn x y) = jn x y)`,
  ASM_SMT_TAC[tr_tensor_tropical_structure]);;

let TR_TENSOR_TROPICAL_CLOSURE = prove
 (`!M e mul jn.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn)
        ==> e IN M /\
            (!x y. x IN M /\ y IN M ==> mul x y IN M) /\
            (!x y. x IN M /\ y IN M ==> jn x y IN M)`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_FACTS]);;

let TR_TENSOR_TROPICAL_AC = prove
 (`!M e mul jn.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn)
        ==> (!x y. x IN M /\ y IN M ==> mul x y = mul y x) /\
            (!x y z. x IN M /\ y IN M /\ z IN M
                     ==> mul (mul x y) z = mul x (mul y z)) /\
            (!x y z. x IN M /\ y IN M /\ z IN M
                     ==> mul x (mul y z) = mul y (mul x z)) /\
            (!x. x IN M ==> mul e x = x) /\
            (!x. x IN M ==> mul x e = x) /\
            (!x. x IN M ==> jn x x = x) /\
            (!x y. x IN M /\ y IN M ==> jn x y = jn y x) /\
            (!x y z. x IN M /\ y IN M /\ z IN M
                     ==> jn (jn x y) z = jn x (jn y z)) /\
            (!x y z. x IN M /\ y IN M /\ z IN M
                     ==> jn x (jn y z) = jn y (jn x z)) /\
            (!x y. x IN M /\ y IN M ==> jn x (jn x y) = jn x y) /\
            (!x y. x IN M /\ y IN M ==> jn y (jn x y) = jn x y)`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_FACTS]);;

let TR_TENSOR_TROPICAL_SUP_DISTRIB_MUL_SUP = prove
 (`!M e mul jn a b c.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        a IN M /\ b IN M /\ c IN M
        ==> mul a (jn b c) = jn (mul a b) (mul a c)`,
  ASM_SMT_TAC[tr_tensor_tropical_sup_distrib; TR_TENSOR_TROPICAL_FACTS]);;

let TR_TENSOR_TROPICAL_POW_IN = prove
 (`!M e mul jn x n.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\ x IN M
        ==> tr_tensor_tropical_pow (M,e,mul,jn) x n IN M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[tr_tensor_tropical_pow]);;

let TR_TENSOR_TROPICAL_POW_ADD = prove
 (`!M e mul jn x m n.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\ x IN M
        ==> tr_tensor_tropical_pow (M,e,mul,jn) x (m + n) =
            mul (tr_tensor_tropical_pow (M,e,mul,jn) x m)
                (tr_tensor_tropical_pow (M,e,mul,jn) x n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SMT_TAC[tr_tensor_tropical_pow; TR_TENSOR_TROPICAL_AC;
    TR_TENSOR_TROPICAL_POW_IN]);;

let TR_TENSOR_TROPICAL_POW_MUL = prove
 (`!M e mul jn x m n.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\ x IN M
        ==> tr_tensor_tropical_pow (M,e,mul,jn)
              (tr_tensor_tropical_pow (M,e,mul,jn) x m) n =
            tr_tensor_tropical_pow (M,e,mul,jn) x (m * n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SMT_TAC[MULT_CLAUSES; tr_tensor_tropical_pow; TR_TENSOR_TROPICAL_POW_ADD]);;

let TR_TENSOR_TROPICAL_MUL_POW = prove
 (`!M e mul jn x y n.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\ x IN M /\ y IN M
        ==> tr_tensor_tropical_pow (M,e,mul,jn) (mul x y) n =
            mul (tr_tensor_tropical_pow (M,e,mul,jn) x n)
                (tr_tensor_tropical_pow (M,e,mul,jn) y n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SMT_TAC[tr_tensor_tropical_pow; TR_TENSOR_TROPICAL_AC;
    TR_TENSOR_TROPICAL_POW_IN]);;

let TR_TENSOR_TROPICAL_POW_E = prove
 (`!M e mul jn n.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn)
        ==> tr_tensor_tropical_pow (M,e,mul,jn) e n = e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SMT_TAC[tr_tensor_tropical_pow; TR_TENSOR_TROPICAL_AC]);;

let TR_TENSOR_TROPICAL_POW_1 = prove
 (`!M e mul jn x.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\ x IN M
        ==> tr_tensor_tropical_pow (M,e,mul,jn) x 1 = x`,
  ASM_SMT_TAC[ONE; tr_tensor_tropical_pow; TR_TENSOR_TROPICAL_AC]);;

let TR_TENSOR_TROPICAL_PROD_RECURSION = prove
 (`!M e mul jn (f:B->A).
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn)
        ==> tr_tensor_tropical_prod (M,e,mul,jn) {} f = e /\
            !i s. FINITE s
                  ==> tr_tensor_tropical_prod (M,e,mul,jn) (i INSERT s) f =
                      if i IN s then tr_tensor_tropical_prod (M,e,mul,jn) s f
                      else if f i IN M /\
                              tr_tensor_tropical_prod (M,e,mul,jn) s f IN M
                      then mul (f i) (tr_tensor_tropical_prod (M,e,mul,jn) s f)
                      else tr_tensor_tropical_prod (M,e,mul,jn) s f`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_CLOSURE; tr_tensor_tropical_prod; FINITE_RECURSION;
    TR_TENSOR_TROPICAL_AC]);;

let TR_TENSOR_TROPICAL_PROD_IN_ANY = prove
 (`!M e mul jn s (f:B->A).
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\ FINITE s
        ==> tr_tensor_tropical_prod (M,e,mul,jn) s f IN M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `f:B->A` o
    MATCH_MP TR_TENSOR_TROPICAL_PROD_RECURSION) THEN
  UNDISCH_TAC `FINITE (s:B->bool)` THEN SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  ASM_SMT_TAC[FINITE_INDUCT_STRONG]);;

let TR_TENSOR_TROPICAL_PROD_CLAUSES = prove
 (`!M e mul jn (f:B->A).
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn)
        ==> tr_tensor_tropical_prod (M,e,mul,jn) {} f = e /\
            !i s. FINITE s /\ ~(i IN s) /\ f i IN M /\
                  (!j. j IN s ==> f j IN M)
                  ==> tr_tensor_tropical_prod (M,e,mul,jn) (i INSERT s) f =
                      mul (f i) (tr_tensor_tropical_prod (M,e,mul,jn) s f)`,
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_PROD_RECURSION; TR_TENSOR_TROPICAL_PROD_IN_ANY]);;

let rec TR_TENSOR_TROPICAL_MEM_PROVE n g =
  if n <= 0 then failwith "TR_TENSOR_TROPICAL_MEM_PROVE" else
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
                         TR_TENSOR_TROPICAL_MEM_PROVE (n - 1)) ORELSE
   (MATCH_MP_TAC TR_TENSOR_TROPICAL_POW_IN THEN REPEAT CONJ_TAC THEN
    TR_TENSOR_TROPICAL_MEM_PROVE (n - 1)) ORELSE
   (MATCH_MP_TAC TR_TENSOR_TROPICAL_PROD_IN_ANY THEN REPEAT CONJ_TAC THEN
    TR_TENSOR_TROPICAL_MEM_PROVE (n - 1))) g;;

let TR_TENSOR_TROPICAL_AC_TAC (asl,w as g) =
  let pat = `tr_tensor_tropical_structure (M:A->bool,e,mul,jn)` in
  let sth = find (fun th -> can (term_match [] pat) (concl th)) (map snd asl) in
  let mm = fst(dest_pair(rand(concl sth))) in
  let ety = fst(dest_fun_ty(type_of mm)) in
  let tms = setify(find_terms (fun t -> type_of t = ety && is_comb t) w) in
  let in_tm = mk_mconst("IN",mk_fun_ty ety (mk_fun_ty (type_of mm) bool_ty)) in
  let mem_tac t =
    TRY(SUBGOAL_THEN (mk_comb(mk_comb(in_tm,t),mm)) ASSUME_TAC THENL
         [TR_TENSOR_TROPICAL_MEM_PROVE 12; ALL_TAC]) in
  (MAP_EVERY mem_tac tms THEN
   ASM_SIMP_TAC[MATCH_MP TR_TENSOR_TROPICAL_AC sth;
                MATCH_MP TR_TENSOR_TROPICAL_CLOSURE sth;
                TR_TENSOR_TROPICAL_POW_IN; TR_TENSOR_TROPICAL_PROD_IN_ANY]) g;;

let TR_TENSOR_TROPICAL_MEM_TAC =
  W(fun (_,w) ->
    if can (dest_binary "IN") w &&
       (match snd(dest_binary "IN" w) with Var("M",_) -> true | _ -> false)
    then TR_TENSOR_TROPICAL_MEM_PROVE 12 else ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Compatible preorders, prices, power units, the catalytic preorder.        *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_compatible = new_definition
 `tr_tensor_tropical_compatible (M:A->bool,e:A,mul:A->A->A,jn:A->A->A) R <=>
        (!x y. x IN M /\ y IN M /\ jn x y = y ==> R x y) /\
        (!x y z. x IN M /\ y IN M /\ z IN M /\ R x y /\ R y z ==> R x z) /\
        (!x y z. x IN M /\ y IN M /\ z IN M /\ R x y
                 ==> R (mul x z) (mul y z)) /\
        (!x y z. x IN M /\ y IN M /\ z IN M /\ R x z /\ R y z
                 ==> R (jn x y) z) /\
        (!x. x IN M ==> R e x)`;;

let tr_tensor_tropical_is_price = new_definition
 `tr_tensor_tropical_is_price (M:A->bool,e:A,mul:A->A->A,jn:A->A->A) R
                              (v:A->real) <=>
        (!x y. x IN M /\ y IN M /\ R x y ==> v x <= v y) /\
        (!x y. x IN M /\ y IN M ==> v (mul x y) = v x + v y) /\
        (!x y. x IN M /\ y IN M ==> v (jn x y) = max (v x) (v y))`;;

let tr_tensor_tropical_is_power_unit = new_definition
 `tr_tensor_tropical_is_power_unit
    (M:A->bool,e:A,mul:A->A->A,jn:A->A->A) R u <=>
        u IN M /\
        !x. x IN M ==> ?n. R x (tr_tensor_tropical_pow (M,e,mul,jn) u n)`;;

let tr_tensor_tropical_catalytic = new_definition
 `tr_tensor_tropical_catalytic (M:A->bool,e:A,mul:A->A->A,jn:A->A->A) R
                               x y <=>
        ?c. c IN M /\ R (mul x c) (mul y c)`;;

let TR_TENSOR_TROPICAL_COMPATIBLE_PROPS = prove
 (`!M e mul jn R.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R
        ==> (!x. x IN M ==> R x x) /\
            (!x y z. x IN M /\ y IN M /\ z IN M /\ R x y /\ R y z ==> R x z) /\
            (!x y z. x IN M /\ y IN M /\ z IN M /\ R x y
                     ==> R (mul x z) (mul y z)) /\
            (!x y z. x IN M /\ y IN M /\ z IN M /\ R x y
                     ==> R (mul z x) (mul z y)) /\
            (!x y a b. x IN M /\ y IN M /\ a IN M /\ b IN M /\ R x a /\ R y b
                       ==> R (mul x y) (mul a b)) /\
            (!x y a b. x IN M /\ y IN M /\ a IN M /\ b IN M /\ R x a /\ R y b
                       ==> R (jn x y) (jn a b)) /\
            (!x y z. x IN M /\ y IN M /\ z IN M /\ R x z /\ R y z
                     ==> R (jn x y) z) /\
            (!x. x IN M ==> R e x) /\
            (!x y. x IN M /\ y IN M ==> R x (mul x y)) /\
            (!x y. x IN M /\ y IN M ==> R x (jn x y)) /\
            (!x y. x IN M /\ y IN M ==> R y (jn x y)) /\
            (!x y. x IN M /\ y IN M /\ jn x y = y ==> R x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_compatible] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "le") (CONJUNCTS_THEN2 (LABEL_TAC "tr")
     (CONJUNCTS_THEN2 (LABEL_TAC "mr")
       (CONJUNCTS_THEN2 (LABEL_TAC "sl") (LABEL_TAC "one")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SUBGOAL_THEN `!x:A. x IN M ==> (R:A->A->bool) x x` (LABEL_TAC "refl") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "le" MATCH_MP_TAC THEN
    TR_TENSOR_TROPICAL_AC_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y z:A. x IN M /\ y IN M /\ z IN M /\ (R:A->A->bool) x y
              ==> R ((mul:A->A->A) z x) (mul z y)`
  (LABEL_TAC "ml") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(mul:A->A->A) z x = mul x z /\ mul z y = mul y z`
      (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN TR_TENSOR_TROPICAL_AC_TAC; ALL_TAC] THEN
    USE_THEN "mr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN M /\ y IN M ==> (R:A->A->bool) x ((jn:A->A->A) x y)`
  (LABEL_TAC "s1") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "le" MATCH_MP_TAC THEN
    TR_TENSOR_TROPICAL_AC_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN M /\ y IN M ==> (R:A->A->bool) y ((jn:A->A->A) x y)`
  (LABEL_TAC "s2") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "le" MATCH_MP_TAC THEN
    TR_TENSOR_TROPICAL_AC_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [USE_THEN "tr" MATCH_MP_TAC THEN EXISTS_TAC `(mul:A->A->A) a y` THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    SUBGOAL_THEN `(R:A->A->bool) ((mul:A->A->A) x e) (mul x y)` MP_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(mul:A->A->A) x e = x` (fun th -> REWRITE_TAC[th]) THEN
    TR_TENSOR_TROPICAL_AC_TAC]);;

let TR_TENSOR_TROPICAL_PROPS_TAC =
  FIRST_ASSUM(fun c -> FIRST_ASSUM(fun s ->
    match CONJUNCTS(MATCH_MP TR_TENSOR_TROPICAL_COMPATIBLE_PROPS (CONJ s c)) with
      [a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12] ->
        LABEL_TAC "refl" a1 THEN LABEL_TAC "trans" a2 THEN
        LABEL_TAC "mulr" a3 THEN LABEL_TAC "mull" a4 THEN
        LABEL_TAC "mul" a5 THEN LABEL_TAC "sup" a6 THEN
        LABEL_TAC "supl" a7 THEN LABEL_TAC "one" a8 THEN
        LABEL_TAC "lemul" a9 THEN LABEL_TAC "lesup1" a10 THEN
        LABEL_TAC "lesup2" a11 THEN LABEL_TAC "le" a12
    | _ -> failwith "TR_TENSOR_TROPICAL_PROPS_TAC"));;

let TR_TENSOR_TROPICAL_COMPATIBLE_POW = prove
 (`!M e mul jn R x y n.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        x IN M /\ y IN M /\ R x y
        ==> R (tr_tensor_tropical_pow (M,e,mul,jn) x n)
              (tr_tensor_tropical_pow (M,e,mul,jn) y n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_pow] THENL
   [USE_THEN "refl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC]);;

let TR_TENSOR_TROPICAL_COMPATIBLE_POW_MONO = prove
 (`!M e mul jn R x m n.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\ x IN M /\ m <= n
        ==> R (tr_tensor_tropical_pow (M,e,mul,jn) x m)
              (tr_tensor_tropical_pow (M,e,mul,jn) x n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TR_TENSOR_TROPICAL_PROPS_TAC THEN
  UNDISCH_TAC `m:num <= n` THEN REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_ADD] THEN
  USE_THEN "lemul" MATCH_MP_TAC THEN CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC);;

let TR_TENSOR_TROPICAL_COMPATIBLE_REUSE = prove
 (`!M e mul jn R x y c n.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        x IN M /\ y IN M /\ c IN M /\ R (mul x c) (mul y c)
        ==> R (mul (tr_tensor_tropical_pow (M,e,mul,jn) x n) c)
              (mul (tr_tensor_tropical_pow (M,e,mul,jn) y n) c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_pow] THENL
   [USE_THEN "refl" MATCH_MP_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(mul:A->A->A) (mul (tr_tensor_tropical_pow (M,e,mul,jn) x n) x) c =
    mul (tr_tensor_tropical_pow (M,e,mul,jn) x n) (mul x c) /\
    mul (mul (tr_tensor_tropical_pow (M,e,mul,jn) y n) y) c =
    mul y (mul (tr_tensor_tropical_pow (M,e,mul,jn) y n) c)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN TR_TENSOR_TROPICAL_AC_TAC; ALL_TAC] THEN
  USE_THEN "trans" MATCH_MP_TAC THEN
  EXISTS_TAC
   `(mul:A->A->A) y (mul (tr_tensor_tropical_pow (M,e,mul,jn) x n) c)` THEN
  REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
   [SUBGOAL_THEN
     `(mul:A->A->A) y (mul (tr_tensor_tropical_pow (M,e,mul,jn) x n) c) =
      mul (tr_tensor_tropical_pow (M,e,mul,jn) x n) (mul y c)`
    SUBST1_TAC THENL [TR_TENSOR_TROPICAL_AC_TAC; ALL_TAC] THEN
    USE_THEN "mull" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC;
    USE_THEN "mull" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC]);;

let TR_TENSOR_TROPICAL_COMPATIBLE_POWERS_OF_CATALYTIC = prove
 (`!M e mul jn R u x y.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u /\
        x IN M /\ y IN M /\ tr_tensor_tropical_catalytic (M,e,mul,jn) R x y
        ==> ?k. !n. R (tr_tensor_tropical_pow (M,e,mul,jn) x n)
                      (mul (tr_tensor_tropical_pow (M,e,mul,jn) y n)
                           (tr_tensor_tropical_pow (M,e,mul,jn) u k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_is_power_unit; tr_tensor_tropical_catalytic] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `k:num` THEN
  X_GEN_TAC `n:num` THEN TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  USE_THEN "trans" MATCH_MP_TAC THEN
  EXISTS_TAC `(mul:A->A->A) (tr_tensor_tropical_pow (M,e,mul,jn) x n) c` THEN
  REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
   [USE_THEN "lemul" MATCH_MP_TAC THEN CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC;
    ALL_TAC] THEN
  USE_THEN "trans" MATCH_MP_TAC THEN
  EXISTS_TAC `(mul:A->A->A) (tr_tensor_tropical_pow (M,e,mul,jn) y n) c` THEN
  REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_COMPATIBLE_REUSE THEN ASM_REWRITE_TAC[];
    USE_THEN "mull" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC]);;

let TR_TENSOR_TROPICAL_IS_PRICE_ONE = prove
 (`!M e mul jn R v.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_is_price (M,e,mul,jn) R v
        ==> v e = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_is_price] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SUBGOAL_THEN `(mul:A->A->A) e e = e` ASSUME_TAC THENL
   [TR_TENSOR_TROPICAL_AC_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_TROPICAL_IS_PRICE_NONNEG = prove
 (`!M e mul jn R v x.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_is_price (M,e,mul,jn) R v /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\ x IN M
        ==> &0 <= v x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(v:A->real) e = &0` (SUBST1_TAC o SYM) THENL
   [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_IS_PRICE_ONE]; ALL_TAC] THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_CLOSURE; tr_tensor_tropical_is_price]);;

let TR_TENSOR_TROPICAL_IS_PRICE_POW = prove
 (`!M e mul jn R v x n.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_is_price (M,e,mul,jn) R v /\ x IN M
        ==> v (tr_tensor_tropical_pow (M,e,mul,jn) x n) = &n * v x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SMT_TAC[tr_tensor_tropical_pow; TR_TENSOR_TROPICAL_IS_PRICE_ONE;
              tr_tensor_tropical_is_price; TR_TENSOR_TROPICAL_POW_IN]);;

let TR_TENSOR_TROPICAL_IS_PRICE_PROD = prove
 (`!M e mul jn R v s (f:B->A).
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_is_price (M,e,mul,jn) R v /\
        FINITE s /\ (!i. i IN s ==> f i IN M)
        ==> v (tr_tensor_tropical_prod (M,e,mul,jn) s f) =
            sum s (\i. v (f i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!i. i IN s ==> (f:B->A) i IN M` THEN
  UNDISCH_TAC `FINITE (s:B->bool)` THEN SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_PROD_CLAUSES;
    SUM_CLAUSES; TR_TENSOR_TROPICAL_IS_PRICE_ONE; tr_tensor_tropical_is_price;
      TR_TENSOR_TROPICAL_PROD_IN_ANY]);;

let TR_TENSOR_TROPICAL_IS_PRICE_WEAKEN = prove
 (`!M e mul jn R S v.
        tr_tensor_tropical_is_price (M:A->bool,e,mul,jn) R v /\
        (!x y. x IN M /\ y IN M /\ S x y ==> R x y)
        ==> tr_tensor_tropical_is_price (M,e,mul,jn) S v`,
  REWRITE_TAC[tr_tensor_tropical_is_price] THEN MESON_TAC[]);;

let TR_TENSOR_TROPICAL_IS_PRICE_SCALE = prove
 (`!M e mul jn R v c.
        tr_tensor_tropical_is_price (M:A->bool,e,mul,jn) R v /\ &0 <= c
        ==> tr_tensor_tropical_is_price (M,e,mul,jn) R (\x. c * v x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_is_price] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[];
    REAL_ARITH_TAC;
    ASM_CASES_TAC `(v:A->real) x <= v y` THENL
     [ASM_SMT_TAC[REAL_LE_LMUL; real_max];
      SUBGOAL_THEN `c * (v:A->real) y <= c * v x` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[real_max] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC]]);;

let TR_TENSOR_TROPICAL_IS_PRICE_ZERO = prove
 (`!M e mul jn R.
        tr_tensor_tropical_is_price (M:A->bool,e,mul,jn) R (\x. &0)`,
  ASM_SMT_TAC[tr_tensor_tropical_is_price]);;

let TR_TENSOR_TROPICAL_EVAL_CONTINUOUS = prove
 (`!M (z:A).
        continuous_map (product_topology M (\x. euclideanreal),euclideanreal)
                       (\v:A->real. v z)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(z:A) IN M` THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `\v:A->real. (ARB:real)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV;
      TOPSPACE_PRODUCT_TOPOLOGY_ALT; IN_ELIM_THM; EXTENSIONAL]]);;

let TR_TENSOR_TROPICAL_CLOSED_LE_ALL = prove
 (`!(top:B topology) (P:K->bool) f g.
        (!k. P k ==> continuous_map (top,euclideanreal) (f k)) /\
        (!k. P k ==> continuous_map (top,euclideanreal) (g k))
        ==> closed_in top
              {x | x IN topspace top /\ !k. P k ==> f k x <= g k x}`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `?k:K. P k` THENL
   [SUBGOAL_THEN
     `{x | x IN topspace top /\ !k. P k ==> (f:K->B->real) k x <= g k x} =
      INTERS {{x | x IN topspace top /\ f k x <= g k x} | P k}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC CLOSED_IN_INTERS THEN CONJ_TAC THENL
       [ASM_SMT_TAC[MEMBER_NOT_EMPTY];
        ASM_SMT_TAC[CLOSED_IN_CONTINUOUS_MAP_REAL_LE]]];
    RULE_ASSUM_TAC(REWRITE_RULE[NOT_EXISTS_THM]) THEN
    ASM_REWRITE_TAC[SET_RULE `{x:B | x IN s} = s`; CLOSED_IN_TOPSPACE]]);;

let TR_TENSOR_TROPICAL_CLOSED_EQ_ALL = prove
 (`!(top:B topology) (P:K->bool) f g.
        (!k. P k ==> continuous_map (top,euclideanreal) (f k)) /\
        (!k. P k ==> continuous_map (top,euclideanreal) (g k))
        ==> closed_in top
              {x | x IN topspace top /\ !k. P k ==> f k x = g k x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN topspace top /\ !k. P k ==> (f:K->B->real) k x = g k x} =
    {x | x IN topspace top /\ !k. P k ==> f k x <= g k x} INTER
    {x | x IN topspace top /\ !k. P k ==> g k x <= f k x}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[CLOSED_IN_INTER; TR_TENSOR_TROPICAL_CLOSED_LE_ALL]]);;

let TR_TENSOR_TROPICAL_IS_CLOSED_PRICE = prove
 (`!M e mul jn R.
        closed_in (product_topology M (\x:A. euclideanreal))
                  {v | EXTENSIONAL M v /\
                       tr_tensor_tropical_is_price (M,e,mul,jn) R v}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{v | EXTENSIONAL M v /\
         tr_tensor_tropical_is_price (M:A->bool,e,mul,jn) R v} =
    {v | v IN topspace(product_topology M (\x. euclideanreal)) /\
         !k. FST k IN M /\ SND k IN M /\ R (FST k) (SND k)
             ==> v (FST k) <= v (SND k)} INTER
    ({v | v IN topspace(product_topology M (\x. euclideanreal)) /\
          !k. FST k IN M /\ SND k IN M
              ==> v (mul (FST k) (SND k)) = v (FST k) + v (SND k)} INTER
     {v | v IN topspace(product_topology M (\x. euclideanreal)) /\
          !k. FST k IN M /\ SND k IN M
              ==> v (jn (FST k) (SND k)) = max (v (FST k)) (v (SND k))})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM;
                tr_tensor_tropical_is_price; TOPSPACE_PRODUCT_TOPOLOGY_ALT;
                TOPSPACE_EUCLIDEANREAL; IN_UNIV; FORALL_PAIR_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC) THENL
   [MATCH_MP_TAC TR_TENSOR_TROPICAL_CLOSED_LE_ALL;
    MATCH_MP_TAC TR_TENSOR_TROPICAL_CLOSED_EQ_ALL;
    MATCH_MP_TAC TR_TENSOR_TROPICAL_CLOSED_EQ_ALL] THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_REAL_ADD; CONTINUOUS_MAP_REAL_MAX;
              TR_TENSOR_TROPICAL_EVAL_CONTINUOUS]);;

let TR_TENSOR_TROPICAL_COMPATIBLE_IS_COMPACT_PRICE = prove
 (`!M e mul jn R u b.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u
        ==> compact_in (product_topology M (\x:A. euclideanreal))
                       {v | EXTENSIONAL M v /\
                            tr_tensor_tropical_is_price (M,e,mul,jn) R v /\
                            v u <= b}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[tr_tensor_tropical_is_power_unit]) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:A->num`)) THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `cartesian_product M (\x:A. real_interval[&0,&((n:A->num) x) * b])` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEANREAL_INTERVAL];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; cartesian_product; IN_REAL_INTERVAL] THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_NONNEG; REAL_LE_TRANS;
      tr_tensor_tropical_is_price; TR_TENSOR_TROPICAL_POW_IN;
      TR_TENSOR_TROPICAL_IS_PRICE_POW; REAL_LE_LMUL];
    SUBGOAL_THEN
     `{v | EXTENSIONAL M v /\
           tr_tensor_tropical_is_price (M:A->bool,e,mul,jn) R v /\ v u <= b} =
      {v | EXTENSIONAL M v /\ tr_tensor_tropical_is_price (M,e,mul,jn) R v} INTER
      {v | v IN topspace(product_topology M (\x. euclideanreal)) /\
           (\v:A->real. v u) v <= (\v:A->real. b) v}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM;
                  TOPSPACE_PRODUCT_TOPOLOGY_ALT; TOPSPACE_EUCLIDEANREAL;
                  IN_UNIV] THEN
      MESON_TAC[];
      ASM_SIMP_TAC[CLOSED_IN_INTER; TR_TENSOR_TROPICAL_IS_CLOSED_PRICE;
        CLOSED_IN_CONTINUOUS_MAP_REAL_LE; TR_TENSOR_TROPICAL_EVAL_CONTINUOUS;
        CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV]]]);;

(* ------------------------------------------------------------------------- *)
(* Cancellative and total preorders; imposing a comparison.                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_cancel_order = new_definition
 `tr_tensor_tropical_cancel_order (M:A->bool,e:A,mul:A->A->A,jn:A->A->A)
                                  R <=>
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        !x y c. x IN M /\ y IN M /\ c IN M /\ R (mul x c) (mul y c)
                ==> R x y`;;

let tr_tensor_tropical_total_order = new_definition
 `tr_tensor_tropical_total_order (M:A->bool,e:A,mul:A->A->A,jn:A->A->A)
                                 R <=>
        tr_tensor_tropical_cancel_order (M,e,mul,jn) R /\
        !x y. x IN M /\ y IN M ==> R x y \/ R y x`;;

let TR_TENSOR_TROPICAL_DISTRIB = prove
 (`!M e mul jn.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn)
        ==> tr_tensor_tropical_structure (M,e,mul,jn) /\
            (!a b c. a IN M /\ b IN M /\ c IN M
                     ==> mul (jn a b) c = jn (mul a c) (mul b c)) /\
            (!a b c. a IN M /\ b IN M /\ c IN M
                     ==> mul a (jn b c) = jn (mul a b) (mul a c))`,
  ASM_SMT_TAC[tr_tensor_tropical_sup_distrib; TR_TENSOR_TROPICAL_SUP_DISTRIB_MUL_SUP]);;

let TR_TENSOR_TROPICAL_CANCEL_ORDER_CONGR = prove
 (`!M e mul jn S S'.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_cancel_order (M,e,mul,jn) S /\
        (!x y. x IN M /\ y IN M ==> (S' x y <=> S x y))
        ==> tr_tensor_tropical_cancel_order (M,e,mul,jn) S'`,
  ASM_SMT_TAC[tr_tensor_tropical_cancel_order; tr_tensor_tropical_compatible;
    TR_TENSOR_TROPICAL_CLOSURE]);;

let TR_TENSOR_TROPICAL_LE_CATALYTIC = prove
 (`!M e mul jn R x y.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        x IN M /\ y IN M /\ R x y
        ==> tr_tensor_tropical_catalytic (M,e,mul,jn) R x y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_catalytic] THEN
  EXISTS_TAC `e:A` THEN
  SUBGOAL_THEN `(mul:A->A->A) x e = x /\ mul y e = y`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
  TR_TENSOR_TROPICAL_AC_TAC);;

let TR_TENSOR_TROPICAL_COMPATIBLE_CATALYTIC_CANCEL_ORDER = prove
 (`!M e mul jn R.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R
        ==> tr_tensor_tropical_cancel_order (M,e,mul,jn)
              (tr_tensor_tropical_catalytic (M,e,mul,jn) R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_DISTRIB) THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  REWRITE_TAC[tr_tensor_tropical_cancel_order; tr_tensor_tropical_compatible;
              tr_tensor_tropical_catalytic] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `e:A` THEN ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC))))) THEN
    EXISTS_TAC `(mul:A->A->A) c d` THEN
    CONJ_TAC THENL [TR_TENSOR_TROPICAL_MEM_TAC; ALL_TAC] THEN
    USE_THEN "trans" MATCH_MP_TAC THEN
    EXISTS_TAC `(mul:A->A->A) (mul y c) d` THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
     [SUBGOAL_THEN `(mul:A->A->A) x (mul c d) = mul (mul x c) d` SUBST1_TAC
      THENL [TR_TENSOR_TROPICAL_AC_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[];
      SUBGOAL_THEN
       `(mul:A->A->A) (mul y c) d = mul (mul y d) c /\
        mul z (mul c d) = mul (mul z d) c`
        (fun th -> REWRITE_TAC[th]) THENL
       [TR_TENSOR_TROPICAL_AC_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(mul:A->A->A) (mul x z) c = mul (mul x c) z /\
      mul (mul y z) c = mul (mul y c) z`
      (fun th -> REWRITE_TAC[th]) THENL
     [TR_TENSOR_TROPICAL_AC_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC))))) THEN
    EXISTS_TAC `(mul:A->A->A) c d` THEN
    CONJ_TAC THENL [TR_TENSOR_TROPICAL_MEM_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(mul:A->A->A) (jn x y) (mul c d) =
      jn (mul (mul x c) d) (mul (mul y d) c) /\
      mul z (mul c d) = mul (mul z c) d`
      (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[] THEN TR_TENSOR_TROPICAL_AC_TAC; ALL_TAC] THEN
    USE_THEN "supl" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
     [ASM_SMT_TAC[];
      SUBGOAL_THEN `(mul:A->A->A) (mul z c) d = mul (mul z d) c`
        SUBST1_TAC THENL [TR_TENSOR_TROPICAL_AC_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[]];
    REPEAT STRIP_TAC THEN EXISTS_TAC `e:A` THEN ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `(mul:A->A->A) c d` THEN
    SUBGOAL_THEN
     `(mul:A->A->A) x (mul c d) = mul (mul x c) d /\
      mul y (mul c d) = mul (mul y c) d`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
    TR_TENSOR_TROPICAL_AC_TAC]);;

let tr_tensor_tropical_impose = new_definition
 `tr_tensor_tropical_impose (M:A->bool,e:A,mul:A->A->A,jn:A->A->A) R a b
                            x y <=>
        ?n. R (mul x (tr_tensor_tropical_pow (M,e,mul,jn) b n))
              (mul y (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) n))`;;

let TR_TENSOR_TROPICAL_LE_IMPOSE = prove
 (`!M e mul jn R a b x y.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        x IN M /\ y IN M /\ R x y
        ==> tr_tensor_tropical_impose (M,e,mul,jn) R a b x y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tropical_impose] THEN
  EXISTS_TAC `0` THEN REWRITE_TAC[tr_tensor_tropical_pow] THEN
  SUBGOAL_THEN `(mul:A->A->A) x e = x /\ mul y e = y`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
  TR_TENSOR_TROPICAL_AC_TAC);;

let TR_TENSOR_TROPICAL_COMPATIBLE_IMPOSE_SELF = prove
 (`!M e mul jn R a b.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\ a IN M /\ b IN M
        ==> tr_tensor_tropical_impose (M,e,mul,jn) R a b a b`,
  REPEAT STRIP_TAC THEN TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  REWRITE_TAC[tr_tensor_tropical_impose] THEN EXISTS_TAC `1` THEN
  SUBGOAL_THEN
   `(mul:A->A->A) a (tr_tensor_tropical_pow (M,e,mul,jn) b 1) = mul b a /\
    tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) 1 = jn a b`
    (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_1] THEN TR_TENSOR_TROPICAL_AC_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_TROPICAL_COMPATIBLE_EXPAND_IMPOSE = prove
 (`!M e mul jn R a b x y n k.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        a IN M /\ b IN M /\ x IN M /\ y IN M /\
        R (mul x (tr_tensor_tropical_pow (M,e,mul,jn) b n))
          (mul y (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) n))
        ==> R (mul x (tr_tensor_tropical_pow (M,e,mul,jn) b (n + k)))
              (mul y (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) (n + k)))`,
  REPEAT STRIP_TAC THEN TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SUBGOAL_THEN
   `(mul:A->A->A) x (tr_tensor_tropical_pow (M,e,mul,jn) b (n + k)) =
    mul (mul x (tr_tensor_tropical_pow (M,e,mul,jn) b n))
        (tr_tensor_tropical_pow (M,e,mul,jn) b k) /\
    mul y (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) (n + k)) =
    mul (mul y (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) n))
        (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) k)`
    (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_ADD] THEN TR_TENSOR_TROPICAL_AC_TAC;
    ALL_TAC] THEN
  USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_COMPATIBLE_POW]);;

let TR_TENSOR_TROPICAL_CANCEL_ORDER_IMPOSED = prove
 (`!M e mul jn R a b.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_cancel_order (M,e,mul,jn) R /\ a IN M /\ b IN M
        ==> tr_tensor_tropical_cancel_order (M,e,mul,jn)
              (tr_tensor_tropical_impose (M,e,mul,jn) R a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_cancel_order] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cancel")) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_DISTRIB) THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  REWRITE_TAC[tr_tensor_tropical_compatible] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_LE_IMPOSE];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[tr_tensor_tropical_impose] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:num`) (X_CHOOSE_TAC `m:num`))))) THEN
    EXISTS_TAC `n + m:num` THEN
    USE_THEN "trans" MATCH_MP_TAC THEN
    EXISTS_TAC
     `(mul:A->A->A) (mul y (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) n))
                    (tr_tensor_tropical_pow (M,e,mul,jn) b m)` THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
     [SUBGOAL_THEN
       `(mul:A->A->A) x (tr_tensor_tropical_pow (M,e,mul,jn) b (n + m)) =
        mul (mul x (tr_tensor_tropical_pow (M,e,mul,jn) b n))
            (tr_tensor_tropical_pow (M,e,mul,jn) b m)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_ADD] THEN TR_TENSOR_TROPICAL_AC_TAC;
        ALL_TAC] THEN
      USE_THEN "mulr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC;
      SUBGOAL_THEN
       `(mul:A->A->A) (mul y (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) n))
                      (tr_tensor_tropical_pow (M,e,mul,jn) b m) =
        mul (mul y (tr_tensor_tropical_pow (M,e,mul,jn) b m))
            (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) n) /\
        mul z (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) (n + m)) =
        mul (mul z (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) m))
            (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) n)`
      (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_ADD] THEN TR_TENSOR_TROPICAL_AC_TAC;
        ALL_TAC] THEN
      USE_THEN "mulr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[tr_tensor_tropical_impose] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)))) THEN
    EXISTS_TAC `n:num` THEN
    SUBGOAL_THEN
     `(mul:A->A->A) (mul x z) (tr_tensor_tropical_pow (M,e,mul,jn) b n) =
      mul (mul x (tr_tensor_tropical_pow (M,e,mul,jn) b n)) z /\
      mul (mul y z) (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) n) =
      mul (mul y (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) n)) z`
    (fun th -> REWRITE_TAC[th]) THENL [TR_TENSOR_TROPICAL_AC_TAC; ALL_TAC] THEN
    USE_THEN "mulr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC;
    REPEAT GEN_TAC THEN
    REWRITE_TAC[tr_tensor_tropical_impose] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:num`) (X_CHOOSE_TAC `m:num`))))) THEN
    EXISTS_TAC `n + m:num` THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_POW_IN;
                TR_TENSOR_TROPICAL_COMPATIBLE_EXPAND_IMPOSE];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_LE_IMPOSE];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[tr_tensor_tropical_impose] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)))) THEN
    EXISTS_TAC `n:num` THEN USE_THEN "cancel" MATCH_MP_TAC THEN
    EXISTS_TAC `c:A` THEN REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THEN
    SUBGOAL_THEN
     `(mul:A->A->A) (mul x (tr_tensor_tropical_pow (M,e,mul,jn) b n)) c =
      mul (mul x c) (tr_tensor_tropical_pow (M,e,mul,jn) b n) /\
      mul (mul y (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) n)) c =
      mul (mul y c) (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) n)`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    TR_TENSOR_TROPICAL_AC_TAC]);;

let TR_TENSOR_TROPICAL_SUP_POW_LE_LEMMA = prove
 (`!M e mul jn R a b z.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        a IN M /\ b IN M /\ z IN M
        ==> !k x. x IN M /\
                  (!i j. i + j = k
                         ==> R (mul (mul x (tr_tensor_tropical_pow
                                              (M,e,mul,jn) a i))
                                    (tr_tensor_tropical_pow (M,e,mul,jn) b j))
                               z)
                  ==> R (mul x (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) k))
                        z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_DISTRIB) THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `0`]) THEN
    ASM_SMT_TAC[tr_tensor_tropical_pow];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(mul:A->A->A) x (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) (SUC k)) =
    jn (mul (mul x a) (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) k))
       (mul (mul x b) (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_tropical_pow] THEN TR_TENSOR_TROPICAL_AC_TAC;
    ALL_TAC] THEN
  USE_THEN "supl" MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THEN
  USE_THEN "ih" MATCH_MP_TAC THEN CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`SUC i`; `j:num`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `SUC j`])] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_pow] THEN TR_TENSOR_TROPICAL_AC_TAC);;

let TR_TENSOR_TROPICAL_CANCEL_ORDER_OF_BOTH = prove
 (`!M e mul jn R a b x y.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_cancel_order (M,e,mul,jn) R /\
        a IN M /\ b IN M /\ x IN M /\ y IN M /\
        tr_tensor_tropical_impose (M,e,mul,jn) R a b x y /\
        tr_tensor_tropical_impose (M,e,mul,jn) R b a x y
        ==> R x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_DISTRIB) THEN
  UNDISCH_TAC `tr_tensor_tropical_cancel_order (M,e,mul,jn) (R:A->A->bool)` THEN
  REWRITE_TAC[tr_tensor_tropical_cancel_order] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cancel")) THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  UNDISCH_TAC `tr_tensor_tropical_impose (M,e,mul,jn) (R:A->A->bool) a b x y` THEN
  UNDISCH_TAC `tr_tensor_tropical_impose (M,e,mul,jn) (R:A->A->bool) b a x y` THEN
  REWRITE_TAC[tr_tensor_tropical_impose] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  USE_THEN "cancel" MATCH_MP_TAC THEN
  EXISTS_TAC `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) (jn a b) (n + m)` THEN
  REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THEN
  MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                 `R:A->A->bool`; `a:A`; `b:A`;
                 `(mul:A->A->A) y
                    (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) (n + m))`]
    TR_TENSOR_TROPICAL_SUP_POW_LE_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [TR_TENSOR_TROPICAL_MEM_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `n:num <= j` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
      REWRITE_RULE[LE_EXISTS]) THEN
    SUBGOAL_THEN `n + m = (n + d) + i:num` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(mul:A->A->A) (mul x (tr_tensor_tropical_pow (M,e,mul,jn) a i))
                    (tr_tensor_tropical_pow (M,e,mul,jn) b (n + d)) =
      mul (mul x (tr_tensor_tropical_pow (M,e,mul,jn) b (n + d)))
          (tr_tensor_tropical_pow (M,e,mul,jn) a i) /\
      mul y (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) ((n + d) + i)) =
      mul (mul y (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) (n + d)))
          (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) i)`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_ADD] THEN TR_TENSOR_TROPICAL_AC_TAC;
      ALL_TAC] THEN
    USE_THEN "mul" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_TROPICAL_COMPATIBLE_EXPAND_IMPOSE];
      ASM_SMT_TAC[TR_TENSOR_TROPICAL_COMPATIBLE_POW]];
    SUBGOAL_THEN `m:num <= i` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `n + m = (m + d) + j:num` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(mul:A->A->A) y (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) ((m + d) + j)) =
      mul (mul y (tr_tensor_tropical_pow (M,e,mul,jn) (jn b a) (m + d)))
          (tr_tensor_tropical_pow (M,e,mul,jn) (jn a b) j)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(jn:A->A->A) b a = jn a b` SUBST1_TAC THENL
       [TR_TENSOR_TROPICAL_AC_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_ADD] THEN TR_TENSOR_TROPICAL_AC_TAC;
      ALL_TAC] THEN
    USE_THEN "mul" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_TROPICAL_COMPATIBLE_EXPAND_IMPOSE];
      ASM_SMT_TAC[TR_TENSOR_TROPICAL_COMPATIBLE_POW]]]);;

let tr_tensor_tropical_bad_directed = new_definition
 `tr_tensor_tropical_bad_directed (M:A->bool,e:A,mul:A->A->A,jn:A->A->A)
                                  bad <=>
        !x y a b.
            bad x y /\ bad a b
            ==> ?p q. bad p q /\
                      !S. tr_tensor_tropical_compatible (M,e,mul,jn) S /\
                          (S x y \/ S a b)
                          ==> S p q`;;

let TR_TENSOR_TROPICAL_CANCEL_ORDER_DIRECTED_UNION = prove
 (`!M e mul jn c.
        (!s. s IN c ==> tr_tensor_tropical_cancel_order
                          (M:A->bool,e,mul,jn) s) /\
        ~(c = {}) /\
        (!s t. s IN c /\ t IN c
               ==> ?r. r IN c /\ (!x y. s x y ==> r x y) /\
                       (!x y. t x y ==> r x y))
        ==> tr_tensor_tropical_cancel_order (M,e,mul,jn)
              (\x y. ?s. s IN c /\ s x y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_cancel_order; tr_tensor_tropical_compatible] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "all")
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dir"))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `s:A->A->bool` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `t:A->A->bool` STRIP_ASSUME_TAC))))) THEN
    USE_THEN "dir" (MP_TAC o SPECL [`s:A->A->bool`; `t:A->A->bool`]) THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `s:A->A->bool` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `t:A->A->bool` STRIP_ASSUME_TAC))))) THEN
    USE_THEN "dir" (MP_TAC o SPECL [`s:A->A->bool`; `t:A->A->bool`]) THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let TR_TENSOR_TROPICAL_COMPATIBLE_EXISTS_TOTAL = prove
 (`!M e mul jn R bad.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        tr_tensor_tropical_bad_directed (M,e,mul,jn) bad /\
        (!x y. bad x y ==> x IN M /\ y IN M) /\
        (!x y. bad x y ==> ~(tr_tensor_tropical_catalytic (M,e,mul,jn) R x y))
        ==> ?S. tr_tensor_tropical_total_order (M,e,mul,jn) S /\
                (!x y. x IN M /\ y IN M /\ R x y ==> S x y) /\
                (!x y. bad x y ==> ~(S x y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "badM") (LABEL_TAC "badcat"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_DISTRIB) THEN
  MP_TAC(ISPEC
   `\P:A#A->bool.
       P SUBSET (M CROSS M) /\
       tr_tensor_tropical_cancel_order (M,e,mul,jn) (\x y. (x,y) IN P) /\
       (!x y. bad x y ==> ~((x,y) IN P)) /\
       (!x y. x IN M /\ y IN M /\
              tr_tensor_tropical_catalytic (M,e,mul,jn) R x y
              ==> (x,y) IN P)`
   ZL_SUBSETS_UNIONS_NONEMPTY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC
       `{(x,y) | (x:A) IN M /\ (y:A) IN M /\
                 tr_tensor_tropical_catalytic (M,e,mul,jn) R x y}` THEN
      ASM_SMT_TAC[IN_CROSS; TR_TENSOR_TROPICAL_CANCEL_ORDER_CONGR;
                  TR_TENSOR_TROPICAL_COMPATIBLE_CATALYTIC_CANCEL_ORDER];
      X_GEN_TAC `c:(A#A->bool)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `P0:A#A->bool`)
        (CONJUNCTS_THEN2 (LABEL_TAC "Q") (LABEL_TAC "ch"))) THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[UNIONS_SUBSET];
        MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                       `IMAGE (\P:A#A->bool. \x y. ((x:A),(y:A)) IN P) c`]
          TR_TENSOR_TROPICAL_CANCEL_ORDER_DIRECTED_UNION) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
            ASM_SMT_TAC[IMAGE_EQ_EMPTY];
            REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
              EXISTS_IN_IMAGE] THEN
            ASM_SMT_TAC[]];
          ASM_SIMP_TAC[IN_UNIONS; EXISTS_IN_IMAGE]];
        ASM_SMT_TAC[IN_UNIONS];
        ASM_SMT_TAC[IN_UNIONS]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A#A->bool`
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "max"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
    (LABEL_TAC "canc") (CONJUNCTS_THEN2 (LABEL_TAC "nbad")
      (LABEL_TAC "cat")))) THEN
  SUBGOAL_THEN
   `!a b. a IN M /\ b IN M /\ ~((a,b) IN (P:A#A->bool))
          ==> ?x y. bad x y /\
                    tr_tensor_tropical_impose (M,e,mul,jn)
                      (\x y. ((x:A),(y:A)) IN P) a b x y`
  (LABEL_TAC "viol") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "nv" o REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM]) THEN
    UNDISCH_TAC `~((a:A,b:A) IN P)` THEN REWRITE_TAC[] THEN
    USE_THEN "max" (MP_TAC o SPEC
     `{(x,y) | (x:A) IN M /\ (y:A) IN M /\
               tr_tensor_tropical_impose (M,e,mul,jn) (\x y. (x,y) IN P)
                 a b x y}`) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[IN_CROSS];
        REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
        MATCH_MP_TAC TR_TENSOR_TROPICAL_CANCEL_ORDER_CONGR THEN
        EXISTS_TAC `tr_tensor_tropical_impose (M,e,mul,jn)
                      (\x y. ((x:A),(y:A)) IN P) a b` THEN
        ASM_SMT_TAC[TR_TENSOR_TROPICAL_CANCEL_ORDER_IMPOSED];
        ASM_SMT_TAC[];
        ASM_SMT_TAC[TR_TENSOR_TROPICAL_LE_IMPOSE];
        REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
        ASM_SMT_TAC[IN_CROSS; TR_TENSOR_TROPICAL_LE_IMPOSE]];
      DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_COMPATIBLE_IMPOSE_SELF;
        tr_tensor_tropical_cancel_order]];
    ALL_TAC] THEN
  EXISTS_TAC `\x y. ((x:A),(y:A)) IN P` THEN
  REWRITE_TAC[tr_tensor_tropical_total_order] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_LE_CATALYTIC]] THEN
  CONJ_TAC THENL [USE_THEN "canc" ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN STRIP_TAC THEN
  REMOVE_THEN "viol" (fun th ->
    MP_TAC(SPECL [`a:A`; `b:A`] th) THEN MP_TAC(SPECL [`b:A`; `a:A`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':A` (X_CHOOSE_THEN `y':A` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `tr_tensor_tropical_bad_directed (M:A->bool,e,mul,jn) bad` THEN
  REWRITE_TAC[tr_tensor_tropical_bad_directed] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:A`; `x':A`; `y':A`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dir")))) THEN
  REMOVE_THEN "nbad" (MP_TAC o SPECL [`p:A`; `q:A`]) THEN
  REMOVE_THEN "badM" (MP_TAC o SPECL [`p:A`; `q:A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                 `\x y. ((x:A),(y:A)) IN P`; `a:A`; `b:A`; `p:A`; `q:A`]
    TR_TENSOR_TROPICAL_CANCEL_ORDER_OF_BOTH) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN USE_THEN "dir" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                   `\x y. ((x:A),(y:A)) IN P`; `a:A`; `b:A`]
      TR_TENSOR_TROPICAL_CANCEL_ORDER_IMPOSED);
    MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                   `\x y. ((x:A),(y:A)) IN P`; `b:A`; `a:A`]
      TR_TENSOR_TROPICAL_CANCEL_ORDER_IMPOSED)] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[tr_tensor_tropical_cancel_order; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Normalization in a total preorder.                                        *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TROPICAL_LE_OF_AMORTIZED = prove
 (`!x y c. (!n. 0 < n ==> &n * x <= &n * y + c) ==> x <= y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `x - y:real` REAL_ARCH) THEN ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num` o SPEC `c:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n + 1`) THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_TROPICAL_IS_POWER_UNIT_MONO = prove
 (`!M e mul jn R S u.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u /\
        (!x y. x IN M /\ y IN M /\ R x y ==> S x y)
        ==> tr_tensor_tropical_is_power_unit (M,e,mul,jn) S u`,
  ASM_SMT_TAC[tr_tensor_tropical_is_power_unit; TR_TENSOR_TROPICAL_POW_IN]);;

let TR_TENSOR_TROPICAL_TOTAL_ORDER_BRACKET = prove
 (`!M e mul jn R u x.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_total_order (M,e,mul,jn) R /\
        tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u /\ x IN M
        ==> ?m. R (tr_tensor_tropical_pow (M,e,mul,jn) u m) x /\
                R x (tr_tensor_tropical_pow (M,e,mul,jn) u (m + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tr_tensor_tropical_total_order (M,e,mul,jn) (R:A->A->bool)` THEN
  REWRITE_TAC[tr_tensor_tropical_total_order; tr_tensor_tropical_cancel_order] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cancel"))
    (LABEL_TAC "total")) THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  UNDISCH_TAC `tr_tensor_tropical_is_power_unit (M,e,mul,jn) (R:A->A->bool) u` THEN
  REWRITE_TAC[tr_tensor_tropical_is_power_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `x:A`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  UNDISCH_TAC `(R:A->A->bool) x (tr_tensor_tropical_pow (M,e,mul,jn) u k)` THEN
  SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `0` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_tropical_pow];
      USE_THEN "trans" MATCH_MP_TAC THEN
      EXISTS_TAC `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) u 0` THEN
      REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THEN
      ASM_SMT_TAC[TR_TENSOR_TROPICAL_COMPATIBLE_POW_MONO]];
    POP_ASSUM(LABEL_TAC "ih") THEN DISCH_TAC THEN
    USE_THEN "total" (MP_TAC o SPECL
     [`x:A`; `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) u k`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[]]);;

let TR_TENSOR_TROPICAL_TOTAL_ORDER_POW_REFLECT = prove
 (`!M e mul jn R u m n.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_total_order (M,e,mul,jn) R /\
        u IN M /\ ~(R u e) /\
        R (tr_tensor_tropical_pow (M,e,mul,jn) u m)
          (tr_tensor_tropical_pow (M,e,mul,jn) u n)
        ==> m <= n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tr_tensor_tropical_total_order (M,e,mul,jn) (R:A->A->bool)` THEN
  REWRITE_TAC[tr_tensor_tropical_total_order; tr_tensor_tropical_cancel_order] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cancel"))
    (LABEL_TAC "total")) THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  UNDISCH_TAC `~((R:A->A->bool) u e)` THEN REWRITE_TAC[] THEN
  USE_THEN "cancel" MATCH_MP_TAC THEN
  EXISTS_TAC `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) u n` THEN
  REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THEN
  SUBGOAL_THEN
   `(mul:A->A->A) u (tr_tensor_tropical_pow (M,e,mul,jn) u n) =
    tr_tensor_tropical_pow (M,e,mul,jn) u (SUC n) /\
    mul e (tr_tensor_tropical_pow (M,e,mul,jn) u n) =
    tr_tensor_tropical_pow (M,e,mul,jn) u n`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[tr_tensor_tropical_pow] THEN TR_TENSOR_TROPICAL_AC_TAC;
    ALL_TAC] THEN
  USE_THEN "trans" MATCH_MP_TAC THEN
  EXISTS_TAC `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) u m` THEN
  REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THEN
  ASM_SMT_TAC[TR_TENSOR_TROPICAL_COMPATIBLE_POW_MONO]);;

let TR_TENSOR_TROPICAL_DIV_LE = prove
 (`!i k m n. 0 < k /\ 0 < n /\ i * n <= m * k ==> &i / &k <= &m / &n`,
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ;
    REAL_OF_NUM_MUL; REAL_OF_NUM_LE]);;

let TR_TENSOR_TROPICAL_TOTAL_ORDER_SLOPE = prove
 (`!M e mul jn R u x.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_total_order (M,e,mul,jn) R /\
        tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u /\
        ~(R u e) /\ x IN M
        ==> ?p. !n. 0 < n
                    ==> !m. (R (tr_tensor_tropical_pow (M,e,mul,jn) u m)
                               (tr_tensor_tropical_pow (M,e,mul,jn) x n)
                             ==> &m <= &n * p) /\
                            (R (tr_tensor_tropical_pow (M,e,mul,jn) x n)
                               (tr_tensor_tropical_pow (M,e,mul,jn) u m)
                             ==> &n * p <= &m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_tropical_compatible (M,e,mul,jn) (R:A->A->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_total_order; tr_tensor_tropical_cancel_order];
    ALL_TAC] THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  SUBGOAL_THEN `(u:A) IN M` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_is_power_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n m k i. 0 < n /\ 0 < k /\
              (R:A->A->bool) (tr_tensor_tropical_pow (M,e,mul,jn) x n)
                             (tr_tensor_tropical_pow (M,e,mul,jn) u m) /\
              R (tr_tensor_tropical_pow (M,e,mul,jn) u i)
                (tr_tensor_tropical_pow (M,e,mul,jn) x k)
              ==> i * n <= m * k`
  (LABEL_TAC "cmp") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_TOTAL_ORDER_POW_REFLECT THEN
    MAP_EVERY EXISTS_TAC [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                          `R:A->A->bool`; `u:A`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "trans" MATCH_MP_TAC THEN
    EXISTS_TAC `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) x (k * n)` THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
     [ALL_TAC; GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM]] THEN
    ASM_SIMP_TAC[GSYM TR_TENSOR_TROPICAL_POW_MUL] THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_COMPATIBLE_POW THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `s = {r | ?n m. 0 < n /\
                   (R:A->A->bool) (tr_tensor_tropical_pow (M,e,mul,jn) u m)
                                  (tr_tensor_tropical_pow (M,e,mul,jn) x n) /\
                   r = &m / &n}` THEN
  SUBGOAL_THEN
   `!n m. 0 < n /\
          (R:A->A->bool) (tr_tensor_tropical_pow (M,e,mul,jn) x n)
                         (tr_tensor_tropical_pow (M,e,mul,jn) u m)
          ==> !r. r IN s ==> r <= &m / &n`
  (LABEL_TAC "upper") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "s" THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_DIV_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_TOTAL_ORDER_BRACKET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(s:real->bool = {}) /\ (?b. !r. r IN s ==> r <= b)`
  ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `&i / &1` THEN
      EXPAND_TAC "s" THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_POW_1];
      EXISTS_TAC `&(i + 1) / &1` THEN ASM_SIMP_TAC[ARITH; TR_TENSOR_TROPICAL_POW_1]];
    ALL_TAC] THEN
  EXISTS_TAC `sup s` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `m:num` THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `&m / &n <= sup s` MP_TAC THENL
     [MP_TAC(SPEC_ALL SUP) THEN ASM_SIMP_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN EXPAND_TAC "s" THEN
      ASM_SMT_TAC[];
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_LT] THEN
      REAL_ARITH_TAC];
    ASM_SMT_TAC[SUP; REAL_LE_RDIV_EQ]]);;

let TR_TENSOR_TROPICAL_TOTAL_ORDER_NORMALIZE = prove
 (`!M e mul jn R u.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_total_order (M,e,mul,jn) R /\
        tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u /\ ~(R u e)
        ==> ?v. tr_tensor_tropical_is_price (M,e,mul,jn) R v /\ v u = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_tropical_compatible (M,e,mul,jn) (R:A->A->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_total_order; tr_tensor_tropical_cancel_order];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN M /\ y IN M ==> (R:A->A->bool) x y \/ R y x`
  (LABEL_TAC "total") THENL
   [ASM_SMT_TAC[tr_tensor_tropical_total_order]; ALL_TAC] THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SUBGOAL_THEN `(u:A) IN M` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_is_power_unit]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                 `R:A->A->bool`; `u:A`] TR_TENSOR_TROPICAL_TOTAL_ORDER_SLOPE) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->real` (LABEL_TAC "slope") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   `!z n m. z IN M /\ 0 < n /\
            (R:A->A->bool) (tr_tensor_tropical_pow (M,e,mul,jn) u m)
                           (tr_tensor_tropical_pow (M,e,mul,jn) z n)
            ==> &m <= &n * (v:A->real) z`
  (LABEL_TAC "sl1") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z n m. z IN M /\ 0 < n /\
            (R:A->A->bool) (tr_tensor_tropical_pow (M,e,mul,jn) z n)
                           (tr_tensor_tropical_pow (M,e,mul,jn) u m)
            ==> &n * (v:A->real) z <= &m`
  (LABEL_TAC "sl2") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z n. z IN M /\ 0 < n
          ==> ?m. (R:A->A->bool) (tr_tensor_tropical_pow (M,e,mul,jn) u m)
                                 (tr_tensor_tropical_pow (M,e,mul,jn) z n) /\
                  R (tr_tensor_tropical_pow (M,e,mul,jn) z n)
                    (tr_tensor_tropical_pow (M,e,mul,jn) u (m + 1))`
  (LABEL_TAC "br") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TROPICAL_TOTAL_ORDER_BRACKET THEN
    ASM_REWRITE_TAC[] THEN TR_TENSOR_TROPICAL_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN M /\ y IN M /\ (R:A->A->bool) x y ==> (v:A->real) x <= v y`
  (LABEL_TAC "mono") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_LE_OF_AMORTIZED THEN EXISTS_TAC `&1` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "br" (MP_TAC o SPECL [`x:A`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    TRANS_TAC REAL_LE_TRANS `&(m + 1)` THEN CONJ_TAC THENL
     [USE_THEN "sl2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_LE_RADD] THEN
      USE_THEN "sl1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "trans" MATCH_MP_TAC THEN
      EXISTS_TAC `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) x n` THEN
      REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THEN
      ASM_SMT_TAC[TR_TENSOR_TROPICAL_COMPATIBLE_POW]];
    ALL_TAC] THEN
  EXISTS_TAC `v:A->real` THEN REWRITE_TAC[tr_tensor_tropical_is_price] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "mono" ACCEPT_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. 0 < n
          ==> &n * (v:A->real) ((mul:A->A->A) x y) <= &n * (v x + v y) + &2 /\
              &n * (v x + v y) <= &n * v (mul x y) + &2`
    (LABEL_TAC "both") THENL
     [ALL_TAC;
      REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THEN
      ASM_MESON_TAC[TR_TENSOR_TROPICAL_LE_OF_AMORTIZED]] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "br" (MP_TAC o SPECL [`x:A`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    USE_THEN "br" (MP_TAC o SPECL [`y:A`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `tr_tensor_tropical_pow (M,e,mul,jn) ((mul:A->A->A) x y) n =
      mul (tr_tensor_tropical_pow (M,e,mul,jn) x n)
          (tr_tensor_tropical_pow (M,e,mul,jn) y n)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_MUL_POW]; ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `&n * (v:A->real) ((mul:A->A->A) x y) <= &((i + 1) + (j + 1))`
      MP_TAC THENL
       [USE_THEN "sl2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [TR_TENSOR_TROPICAL_MEM_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
         `tr_tensor_tropical_pow (M,e,mul,jn) (u:A) ((i + 1) + (j + 1)) =
          mul (tr_tensor_tropical_pow (M,e,mul,jn) u (i + 1))
              (tr_tensor_tropical_pow (M,e,mul,jn) u (j + 1))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_ADD]; ALL_TAC] THEN
        USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC;
        ASM_SMT_TAC[]];
      SUBGOAL_THEN `&(i + j) <= &n * (v:A->real) ((mul:A->A->A) x y)` MP_TAC THENL
       [USE_THEN "sl1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [TR_TENSOR_TROPICAL_MEM_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_ADD] THEN
        USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC;
        ASM_SMT_TAC[]]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:A->real) x <= v ((jn:A->A->A) x y) /\ v y <= v (jn x y)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    USE_THEN "total" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THENL
     [SUBGOAL_THEN `(v:A->real) ((jn:A->A->A) x y) <= v y` MP_TAC THENL
       [ASM_SMT_TAC[];
        ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `(v:A->real) ((jn:A->A->A) x y) <= v x` MP_TAC THENL
       [ASM_SMT_TAC[];
        ASM_REAL_ARITH_TAC]];
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_POW_1]]);;

(* ------------------------------------------------------------------------- *)
(* Comparison.                                                               *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TROPICAL_COMPATIBLE_WEAK_SEPARATE = prove
 (`!M e mul jn R u x y.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u /\
        x IN M /\ y IN M /\
        ~(tr_tensor_tropical_catalytic (M,e,mul,jn) R x y)
        ==> ?v. tr_tensor_tropical_is_price (M,e,mul,jn) R v /\
                v u = &1 /\ v y <= v x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_DISTRIB) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                 `R:A->A->bool`; `\a:A b:A. a = x /\ b = y`]
    TR_TENSOR_TROPICAL_COMPATIBLE_EXISTS_TOTAL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_bad_directed];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:A->A->bool` (CONJUNCTS_THEN2 (LABEL_TAC "tot")
    (CONJUNCTS_THEN2 (LABEL_TAC "RS") (LABEL_TAC "nb")))) THEN
  USE_THEN "nb" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `tr_tensor_tropical_compatible (M,e,mul,jn) (S:A->A->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_total_order; tr_tensor_tropical_cancel_order];
    ALL_TAC] THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  SUBGOAL_THEN `~((S:A->A->bool) u e)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((S:A->A->bool) x y)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `tr_tensor_tropical_is_power_unit (M,e,mul,jn) (R:A->A->bool) u` THEN
    REWRITE_TAC[tr_tensor_tropical_is_power_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `x:A`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
    USE_THEN "trans" MATCH_MP_TAC THEN
    EXISTS_TAC `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) u m` THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
     [USE_THEN "RS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      TR_TENSOR_TROPICAL_MEM_TAC;
      USE_THEN "trans" MATCH_MP_TAC THEN EXISTS_TAC `e:A` THEN
      REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
       [MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                       `S:A->A->bool`; `u:A`; `e:A`; `m:num`]
          TR_TENSOR_TROPICAL_COMPATIBLE_POW) THEN
        ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_E];
        USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                 `S:A->A->bool`; `u:A`] TR_TENSOR_TROPICAL_TOTAL_ORDER_NORMALIZE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_POWER_UNIT_MONO]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `v:A->real` THEN ASM_SMT_TAC[tr_tensor_tropical_is_price;
    tr_tensor_tropical_total_order]);;

let TR_TENSOR_TROPICAL_COMPATIBLE_CATALYTIC_COMPARISON = prove
 (`!M e mul jn R u x y m.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u /\
        x IN M /\ y IN M /\
        (!v. tr_tensor_tropical_is_price (M,e,mul,jn) R v ==> v x <= v y)
        ==> tr_tensor_tropical_catalytic (M,e,mul,jn) R
              (tr_tensor_tropical_pow (M,e,mul,jn) x m)
              (mul (tr_tensor_tropical_pow (M,e,mul,jn) y m) u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "le")))))) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_DISTRIB) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SUBGOAL_THEN `(u:A) IN M` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_is_power_unit]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                 `R:A->A->bool`; `u:A`;
                 `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) x m`;
                 `(mul:A->A->A) (tr_tensor_tropical_pow (M,e,mul,jn) y m) u`]
    TR_TENSOR_TROPICAL_COMPATIBLE_WEAK_SEPARATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(v:A->real) ((mul:A->A->A) (tr_tensor_tropical_pow (M,e,mul,jn) y m) u) =
    &m * v y + &1 /\
    v (tr_tensor_tropical_pow (M,e,mul,jn) x m) = &m * v x`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(v:A->real) (tr_tensor_tropical_pow (M,e,mul,jn) y m) = &m * v y /\
      v (tr_tensor_tropical_pow (M,e,mul,jn) x m) = &m * v x`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ASM_SIMP_TAC[TR_TENSOR_TROPICAL_IS_PRICE_POW]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`tr_tensor_tropical_pow (M:A->bool,e,mul,jn) y m`; `u:A`] o
     CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[tr_tensor_tropical_is_price]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->real) x <= v y` ASSUME_TAC THENL
   [USE_THEN "le" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&m * (v:A->real) x <= &m * v y` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let TR_TENSOR_TROPICAL_COMPATIBLE_ITERATES = prove
 (`!M e mul jn R u x y m.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u /\
        x IN M /\ y IN M /\
        (!v. tr_tensor_tropical_is_price (M,e,mul,jn) R v ==> v x <= v y)
        ==> ?j. 0 < j /\
                R (tr_tensor_tropical_pow (M,e,mul,jn) x (m * j))
                  (mul (tr_tensor_tropical_pow (M,e,mul,jn) y (m * j))
                       (tr_tensor_tropical_pow (M,e,mul,jn) u j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_DISTRIB) THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SUBGOAL_THEN `(u:A) IN M` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_is_power_unit]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                 `R:A->A->bool`; `u:A`;
                 `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) x (m * 2)`;
                 `(mul:A->A->A) (tr_tensor_tropical_pow (M,e,mul,jn) y (m * 2)) u`]
    TR_TENSOR_TROPICAL_COMPATIBLE_POWERS_OF_CATALYTIC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_COMPATIBLE_CATALYTIC_COMPARISON] THEN CONJ_TAC THEN
    TR_TENSOR_TROPICAL_MEM_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (MP_TAC o SPEC `k + 1`)) THEN
  SUBGOAL_THEN
   `tr_tensor_tropical_pow (M,e,mul,jn)
      (tr_tensor_tropical_pow (M,e,mul,jn) (x:A) (m * 2)) (k + 1) =
    tr_tensor_tropical_pow (M,e,mul,jn) x (m * (2 * (k + 1))) /\
    tr_tensor_tropical_pow (M,e,mul,jn)
      (tr_tensor_tropical_pow (M,e,mul,jn) (y:A) (m * 2)) (k + 1) =
    tr_tensor_tropical_pow (M,e,mul,jn) y (m * (2 * (k + 1))) /\
    tr_tensor_tropical_pow (M,e,mul,jn) (u:A) (2 * k + 1) =
    (mul:A->A->A) (tr_tensor_tropical_pow (M,e,mul,jn) u (k + 1))
                  (tr_tensor_tropical_pow (M,e,mul,jn) u k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_MUL] THEN
    REPEAT CONJ_TAC THENL
     [AP_TERM_TAC THEN ARITH_TAC;
      AP_TERM_TAC THEN ARITH_TAC;
      SUBGOAL_THEN `2 * k + 1 = (k + 1) + k` SUBST1_TAC THENL
       [ARITH_TAC; ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_ADD]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_TROPICAL_MUL_POW; TR_TENSOR_TROPICAL_POW_IN] THEN
  DISCH_TAC THEN EXISTS_TAC `2 * (k + 1)` THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  USE_THEN "trans" MATCH_MP_TAC THEN
  EXISTS_TAC
   `(mul:A->A->A) (tr_tensor_tropical_pow (M,e,mul,jn) y (m * (2 * (k + 1))))
                  (tr_tensor_tropical_pow (M,e,mul,jn) (u:A) (2 * k + 1))` THEN
  REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[] THEN TR_TENSOR_TROPICAL_AC_TAC;
    USE_THEN "mull" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THEN
    ASM_SMT_TAC[TR_TENSOR_TROPICAL_COMPATIBLE_POW_MONO]]);;

(* ------------------------------------------------------------------------- *)
(* Price extension.                                                          *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_tropical_constraints = new_definition
 `tr_tensor_tropical_constraints (M:A->bool,e:A,mul:A->A->A,jn:A->A->A)
                                 L U <=>
        L e (&0) /\
        (!x p. x IN M /\ L x p ==> U x p) /\
        (!x y p q. x IN M /\ y IN M /\ L x p /\ L y q ==> L (mul x y) (p + q)) /\
        (!x y p q. x IN M /\ y IN M /\ U x p /\ U y q ==> U (mul x y) (p + q)) /\
        (!x y p q. x IN M /\ y IN M /\ U x p /\ U y q
                   ==> U (jn x y) (max p q))`;;

let tr_tensor_tropical_consistent = new_definition
 `tr_tensor_tropical_consistent (M:A->bool,e:A,mul:A->A->A,jn:A->A->A)
                                R L U <=>
        !x y p q. x IN M /\ y IN M /\ L x p /\ U y q /\ R x y ==> p <= q`;;

let TR_TENSOR_TROPICAL_CONSTRAINTS_POW = prove
 (`!M e mul jn L U x p n.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_constraints (M,e,mul,jn) L U /\
        x IN M /\ L x p
        ==> L (tr_tensor_tropical_pow (M,e,mul,jn) x n) (&n * p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_constraints] THEN
  STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_pow] THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO];
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    TR_TENSOR_TROPICAL_MEM_TAC]);;

let TR_TENSOR_TROPICAL_CONSTRAINTS_POW_UPPER = prove
 (`!M e mul jn L U x p n.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_constraints (M,e,mul,jn) L U /\
        x IN M /\ U x p
        ==> U (tr_tensor_tropical_pow (M,e,mul,jn) x n) (&n * p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_tropical_constraints] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "up")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "um")
       ASSUME_TAC)))) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[tr_tensor_tropical_pow] THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
    USE_THEN "um" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    TR_TENSOR_TROPICAL_MEM_TAC]);;

let TR_TENSOR_TROPICAL_COMPATIBLE_TOTAL_CONSISTENT = prove
 (`!M e mul jn R u c L U.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u /\ U u c /\
        tr_tensor_tropical_constraints (M,e,mul,jn) L U /\
        tr_tensor_tropical_consistent (M,e,mul,jn) R L U
        ==> ?S. tr_tensor_tropical_total_order (M,e,mul,jn) S /\
                (!x y. x IN M /\ y IN M /\ R x y ==> S x y) /\
                tr_tensor_tropical_consistent (M,e,mul,jn) S L U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_DISTRIB) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SUBGOAL_THEN `(u:A) IN M` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_is_power_unit]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_tropical_constraints]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "up")
    (CONJUNCTS_THEN2 (LABEL_TAC "lm") (CONJUNCTS_THEN2 (LABEL_TAC "um")
      (LABEL_TAC "us"))))) THEN
  MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                 `R:A->A->bool`;
                 `\x y. (x:A) IN M /\ y IN M /\
                        ?p q. (L:A->real->bool) x p /\ (U:A->real->bool) y q /\
                              q < p`]
    TR_TENSOR_TROPICAL_COMPATIBLE_EXISTS_TOTAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_tropical_bad_directed] THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `p:real` (X_CHOOSE_THEN `q:real` STRIP_ASSUME_TAC))))
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC))))) THEN
      MAP_EVERY EXISTS_TAC
       [`(mul:A->A->A) x a`; `(jn:A->A->A) ((mul:A->A->A) y a) (mul x b)`] THEN
      CONJ_TAC THENL
       [REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THEN
        MAP_EVERY EXISTS_TAC [`p + r:real`; `max (q + r) (p + s):real`] THEN
        ASM_SMT_TAC[];
        ASM_SMT_TAC[TR_TENSOR_TROPICAL_COMPATIBLE_PROPS]];
      SIMP_TAC[];
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `p:real` (X_CHOOSE_THEN `q:real` STRIP_ASSUME_TAC)))) THEN
      DISCH_TAC THEN
      MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_COMPATIBLE_POWERS_OF_CATALYTIC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
      UNDISCH_TAC `(q:real) < p` THEN REWRITE_TAC[REAL_NOT_LT] THEN
      MATCH_MP_TAC TR_TENSOR_TROPICAL_LE_OF_AMORTIZED THEN
      EXISTS_TAC `&k * c` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      UNDISCH_TAC `tr_tensor_tropical_consistent (M,e,mul,jn) (R:A->A->bool) L U` THEN
      REWRITE_TAC[tr_tensor_tropical_consistent] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`tr_tensor_tropical_pow (M:A->bool,e,mul,jn) x n`;
        `(mul:A->A->A) (tr_tensor_tropical_pow (M,e,mul,jn) y n)
                       (tr_tensor_tropical_pow (M,e,mul,jn) u k)`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_CONSTRAINTS_POW];
        USE_THEN "um" MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THEN
        ASM_SIMP_TAC[TR_TENSOR_TROPICAL_CONSTRAINTS_POW_UPPER]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:A->A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nb")))) THEN
  EXISTS_TAC `S:A->A->bool` THEN ASM_SMT_TAC[tr_tensor_tropical_consistent;
    REAL_NOT_LT]);;

let TR_TENSOR_TROPICAL_COMPATIBLE_EXTEND = prove
 (`!M e mul jn R u c L U.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u /\ U u c /\
        tr_tensor_tropical_constraints (M,e,mul,jn) L U /\
        tr_tensor_tropical_consistent (M,e,mul,jn) R L U
        ==> ?v. tr_tensor_tropical_is_price (M,e,mul,jn) R v /\
                (!x p. x IN M /\ L x p ==> v x = p) /\
                (!x p. x IN M /\ U x p ==> v x <= p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_DISTRIB) THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SUBGOAL_THEN `(u:A) IN M` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_is_power_unit]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_tropical_constraints]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "up")
    (CONJUNCTS_THEN2 (LABEL_TAC "lm") (CONJUNCTS_THEN2 (LABEL_TAC "um")
      (LABEL_TAC "us"))))) THEN
  FIRST_ASSUM(LABEL_TAC "consR" o
    GEN_REWRITE_RULE I [tr_tensor_tropical_consistent]) THEN
  ASM_CASES_TAC `?w d. w IN M /\ (L:A->real->bool) w d /\ &0 < d` THENL
   [ALL_TAC;
    FIRST_X_ASSUM(LABEL_TAC "nohex" o
      REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM; REAL_NOT_LT]) THEN
    SUBGOAL_THEN `!x p. x IN M /\ (U:A->real->bool) x p ==> &0 <= p`
    (LABEL_TAC "Unn") THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `\x:A. &0` THEN ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_ZERO]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w:A` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_COMPATIBLE_TOTAL_CONSISTENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:A->A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "RS")
      (LABEL_TAC "consS" o REWRITE_RULE[tr_tensor_tropical_consistent])))) THEN
  SUBGOAL_THEN `tr_tensor_tropical_compatible (M,e,mul,jn) (S:A->A->bool) /\
                !x y. x IN M /\ y IN M ==> S x y \/ S y x`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "totS")) THENL
   [ASM_SMT_TAC[tr_tensor_tropical_total_order; tr_tensor_tropical_cancel_order];
    ALL_TAC] THEN
  TR_TENSOR_TROPICAL_PROPS_TAC THEN
  SUBGOAL_THEN `tr_tensor_tropical_is_power_unit (M,e,mul,jn) (S:A->A->bool) w`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_tropical_is_power_unit] THEN
    X_CHOOSE_TAC `k:num` (SPEC `c / d:real` REAL_ARCH_LT) THEN
    SUBGOAL_THEN
     `(S:A->A->bool) u (tr_tensor_tropical_pow (M,e,mul,jn) w k)`
    ASSUME_TAC THENL
     [USE_THEN "totS" (MP_TAC o SPECL
       [`u:A`; `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) w k`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC; ALL_TAC] THEN
      STRIP_TAC THEN
      USE_THEN "consS" (MP_TAC o SPECL
       [`tr_tensor_tropical_pow (M:A->bool,e,mul,jn) w k`; `u:A`;
        `&k * d`; `c:real`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [TR_TENSOR_TROPICAL_MEM_TAC;
          ASM_SIMP_TAC[TR_TENSOR_TROPICAL_CONSTRAINTS_POW]];
        ASM_SMT_TAC[REAL_LT_LDIV_EQ]];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    UNDISCH_TAC `tr_tensor_tropical_is_power_unit (M,e,mul,jn) (R:A->A->bool) u` THEN
    REWRITE_TAC[tr_tensor_tropical_is_power_unit] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `k * n:num` THEN
    USE_THEN "trans" MATCH_MP_TAC THEN
    EXISTS_TAC `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) u n` THEN
    REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
     [USE_THEN "RS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      TR_TENSOR_TROPICAL_MEM_TAC;
      SUBGOAL_THEN
       `tr_tensor_tropical_pow (M,e,mul,jn) (w:A) (k * n) =
        tr_tensor_tropical_pow (M,e,mul,jn)
          (tr_tensor_tropical_pow (M,e,mul,jn) w k) n`
      SUBST1_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_POW_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC TR_TENSOR_TROPICAL_COMPATIBLE_POW THEN ASM_REWRITE_TAC[] THEN
      TR_TENSOR_TROPICAL_MEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((S:A->A->bool) w e)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "consS" (MP_TAC o SPECL [`w:A`; `e:A`; `d:real`; `&0`]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                 `S:A->A->bool`; `w:A`] TR_TENSOR_TROPICAL_TOTAL_ORDER_NORMALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:A->real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `v = \x:A. d * v0 x` THEN
  SUBGOAL_THEN `tr_tensor_tropical_is_price (M,e,mul,jn) (S:A->A->bool) v /\
                (v:A->real) w = d`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[TR_TENSOR_TROPICAL_IS_PRICE_SCALE; REAL_LT_IMP_LE;
      REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x n. x IN M
          ==> (v:A->real) (tr_tensor_tropical_pow (M,e,mul,jn) x n) = &n * v x`
  (LABEL_TAC "vpow") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_TROPICAL_IS_PRICE_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN M /\ y IN M /\ (S:A->A->bool) x y ==> (v:A->real) x <= v y`
  (LABEL_TAC "vmono") THENL
   [ASM_SMT_TAC[tr_tensor_tropical_is_price]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x n. x IN M /\ 0 < n
          ==> ?m. (S:A->A->bool) (tr_tensor_tropical_pow (M,e,mul,jn) w m)
                                 (tr_tensor_tropical_pow (M,e,mul,jn) x n) /\
                  S (tr_tensor_tropical_pow (M,e,mul,jn) x n)
                    (tr_tensor_tropical_pow (M,e,mul,jn) w (m + 1)) /\
                  &m * d <= &n * (v:A->real) x /\ &n * v x <= &(m + 1) * d`
  (LABEL_TAC "br") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`; `S:A->A->bool`;
                   `w:A`; `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) x n`]
      TR_TENSOR_TROPICAL_TOTAL_ORDER_BRACKET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN TR_TENSOR_TROPICAL_MEM_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_THEN `(v:A->real) w = d` (SUBST_ALL_TAC o SYM) THEN
    USE_THEN "vpow" (fun th ->
      SIMP_TAC[GSYM th; ASSUME `(x:A) IN M`; ASSUME `(w:A) IN M`]) THEN
    CONJ_TAC THEN USE_THEN "vmono" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x p. x IN M /\ (U:A->real->bool) x p ==> (v:A->real) x <= p`
  (LABEL_TAC "vup") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TROPICAL_LE_OF_AMORTIZED THEN
    EXISTS_TAC `d:real` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "br" (MP_TAC o SPECL [`x:A`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    SUBGOAL_THEN `&m * d <= &n * p` MP_TAC THENL
     [USE_THEN "consS" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`tr_tensor_tropical_pow (M:A->bool,e,mul,jn) w m`;
        `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) x n`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_CONSTRAINTS_POW];
        ASM_SIMP_TAC[TR_TENSOR_TROPICAL_CONSTRAINTS_POW_UPPER]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `v:A->real` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_TROPICAL_IS_PRICE_WEAKEN];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
     [USE_THEN "vup" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_TROPICAL_LE_OF_AMORTIZED THEN
    EXISTS_TAC `d:real` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "br" (MP_TAC o SPECL [`x:A`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    SUBGOAL_THEN `&n * p <= &(m + 1) * d` MP_TAC THENL
     [USE_THEN "consS" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`tr_tensor_tropical_pow (M:A->bool,e,mul,jn) x n`;
        `tr_tensor_tropical_pow (M:A->bool,e,mul,jn) w (m + 1)`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TR_TENSOR_TROPICAL_MEM_TAC THENL
       [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_CONSTRAINTS_POW];
        USE_THEN "up" MATCH_MP_TAC THEN CONJ_TAC THENL
         [TR_TENSOR_TROPICAL_MEM_TAC;
          ASM_SIMP_TAC[TR_TENSOR_TROPICAL_CONSTRAINTS_POW]]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC;
    USE_THEN "vup" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Special cases of extension.                                               *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_TROPICAL_COMPATIBLE_EXTEND_IMAGE = prove
 (`!M e mul jn R M' e' mul' jn' S v (f:B->A) u.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        tr_tensor_tropical_structure (M':B->bool,e',mul',jn') /\
        tr_tensor_tropical_is_price (M',e',mul',jn') S v /\
        (!x. x IN M' ==> f x IN M) /\ f e' = e /\
        (!x y. x IN M' /\ y IN M' ==> f (mul' x y) = mul (f x) (f y)) /\
        (!x y. x IN M' /\ y IN M' ==> f (jn' x y) = jn (f x) (f y)) /\
        (!x y. x IN M' /\ y IN M' /\ R (f x) (f y) ==> S x y) /\
        u IN M' /\ tr_tensor_tropical_is_power_unit (M,e,mul,jn) R (f u)
        ==> ?w. tr_tensor_tropical_is_price (M,e,mul,jn) R w /\
                !x. x IN M' ==> w (f x) = v x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "fM") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "fmul") (CONJUNCTS_THEN2 (LABEL_TAC "fjn")
      (CONJUNCTS_THEN2 (LABEL_TAC "refl") (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)))))))))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_tropical_is_price]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vmono")
    (CONJUNCTS_THEN2 (LABEL_TAC "vmul") (LABEL_TAC "vjn"))) THEN
  MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                 `R:A->A->bool`; `(f:B->A) u`; `(v:B->real) u`;
                 `\x p. ?b. b IN M' /\ (f:B->A) b = x /\ (v:B->real) b = p`;
                 `\x p. ?b. b IN M' /\ (f:B->A) b = x /\ (v:B->real) b = p`]
    TR_TENSOR_TROPICAL_COMPATIBLE_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_constraints; tr_tensor_tropical_consistent;
      TR_TENSOR_TROPICAL_CLOSURE; TR_TENSOR_TROPICAL_IS_PRICE_ONE];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let tr_tensor_tropical_upper_join_RULES,
    tr_tensor_tropical_upper_join_INDUCT,
    tr_tensor_tropical_upper_join_CASES = new_inductive_definition
 `(!x. x IN M
       ==> tr_tensor_tropical_upper_join (M:A->bool) (jn:A->A->A)
                                         (r:A->real) x (r x)) /\
  (!x y p q. tr_tensor_tropical_upper_join M jn r x p /\
             tr_tensor_tropical_upper_join M jn r y q
             ==> tr_tensor_tropical_upper_join M jn r (jn x y) (max p q))`;;

let TR_TENSOR_TROPICAL_UPPER_JOIN_IN = prove
 (`!M e mul jn r x p.
        tr_tensor_tropical_structure (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_upper_join M jn r x p
        ==> x IN M`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SPEC_TAC(`p:real`,`p:real`) THEN SPEC_TAC(`x:A`,`x:A`) THEN
  MATCH_MP_TAC tr_tensor_tropical_upper_join_INDUCT THEN ASM_SIMP_TAC[]);;

let TR_TENSOR_TROPICAL_UPPER_JOIN_MUL = prove
 (`!M e mul jn r x y p q.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        (!x y. x IN M /\ y IN M ==> r (mul x y) = r x + r y) /\
        tr_tensor_tropical_upper_join M jn r x p /\
        tr_tensor_tropical_upper_join M jn r y q
        ==> tr_tensor_tropical_upper_join M jn r (mul x y) (p + q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rmul")
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_DISTRIB) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_CLOSURE) THEN
  SUBGOAL_THEN
   `!x0 p0. tr_tensor_tropical_upper_join M jn r x0 p0
            ==> (x0:A) IN M /\
                !y0 q0. tr_tensor_tropical_upper_join M jn r y0 q0
                        ==> tr_tensor_tropical_upper_join M jn r (mul x0 y0)
                              (p0 + q0)`
  (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC tr_tensor_tropical_upper_join_INDUCT THEN CONJ_TAC THENL
   [X_GEN_TAC `x0:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!y0 q0. tr_tensor_tropical_upper_join M jn r y0 q0
              ==> (y0:A) IN M /\
                  tr_tensor_tropical_upper_join M jn r (mul x0 y0)
                    ((r:A->real) x0 + q0)`
    (fun th -> MESON_TAC[th]) THEN
    MATCH_MP_TAC tr_tensor_tropical_upper_join_INDUCT THEN CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_tropical_upper_join_RULES];
      MAP_EVERY X_GEN_TAC [`y1:A`; `y2:A`; `q1:real`; `q2:real`] THEN
      STRIP_TAC THEN CONJ_TAC THENL [TR_TENSOR_TROPICAL_MEM_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(mul:A->A->A) x0 (jn y1 y2) = jn (mul x0 y1) (mul x0 y2) /\
        (r:A->real) x0 + max q1 q2 = max (r x0 + q1) (r x0 + q2)`
      (fun th -> REWRITE_TAC[th]) THENL
       [CONJ_TAC THENL [ASM_SIMP_TAC[]; REAL_ARITH_TAC]; ALL_TAC] THEN
      ASM_SMT_TAC[tr_tensor_tropical_upper_join_RULES]];
    MAP_EVERY X_GEN_TAC [`x1:A`; `x2:A`; `p1:real`; `p2:real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "i1"))
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "i2"))) THEN
    CONJ_TAC THENL [TR_TENSOR_TROPICAL_MEM_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(mul:A->A->A) (jn x1 x2) y0 = jn (mul x1 y0) (mul x2 y0) /\
      max p1 p2 + q0 = max (p1 + q0) (p2 + q0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_UPPER_JOIN_IN]; REAL_ARITH_TAC];
        ALL_TAC] THEN
    ASM_SMT_TAC[tr_tensor_tropical_upper_join_RULES]]);;

let TR_TENSOR_TROPICAL_COMPATIBLE_EXTEND_MOVE = prove
 (`!M e mul jn R u M' e' mul' jn' S v (f:B->A) r mv.
        tr_tensor_tropical_sup_distrib (M:A->bool,e,mul,jn) /\
        tr_tensor_tropical_compatible (M,e,mul,jn) R /\
        tr_tensor_tropical_is_power_unit (M,e,mul,jn) R u /\
        tr_tensor_tropical_structure (M':B->bool,e',mul',jn') /\
        tr_tensor_tropical_is_price (M',e',mul',jn') S v /\
        (!x. x IN M' ==> f x IN M) /\ f e' = e /\
        (!x y. x IN M' /\ y IN M' ==> f (mul' x y) = mul (f x) (f y)) /\
        (!x y. x IN M /\ y IN M ==> r (mul x y) = r x + r y) /\
        (!b. b IN M' ==> r (f b) = v b) /\
        (!x y b c. x IN M /\ y IN M /\ b IN M' /\ c IN M' /\
                   mv x b /\ mv y c
                   ==> mv (jn x y) (jn' b c)) /\
        (!b x c. b IN M' /\ x IN M /\ c IN M' /\ R (f b) x /\ mv x c
                 ==> S b c) /\
        (!x. x IN M ==> ?b. b IN M' /\ mv x b /\ v b <= r x)
        ==> ?w. tr_tensor_tropical_is_price (M,e,mul,jn) R w /\
                (!b. b IN M' ==> w (f b) = v b) /\
                (!x. x IN M ==> w x <= r x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fM")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fmul")
      (CONJUNCTS_THEN2 (LABEL_TAC "rmul") (CONJUNCTS_THEN2 (LABEL_TAC "rf")
       (CONJUNCTS_THEN2 (LABEL_TAC "mvj") (CONJUNCTS_THEN2 (LABEL_TAC "tr")
        (LABEL_TAC "cheap"))))))))))))) THEN
  SUBGOAL_THEN `(v:B->real) e' = &0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_TROPICAL_IS_PRICE_ONE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M':B->bool`; `e':B`; `mul':B->B->B`; `jn':B->B->B`]
    TR_TENSOR_TROPICAL_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "m'mul")
    (LABEL_TAC "m'jn"))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tr_tensor_tropical_is_price]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vmono")
    (CONJUNCTS_THEN2 (LABEL_TAC "vmul") (LABEL_TAC "vjn"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_TROPICAL_DISTRIB) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_TROPICAL_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN M` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tropical_is_power_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x p. tr_tensor_tropical_upper_join M jn r x p
          ==> (x:A) IN M /\
              ?b. (b:B) IN M' /\ mv x b /\ (v:B->real) b <= p`
  (LABEL_TAC "move") THENL
   [MATCH_MP_TAC tr_tensor_tropical_upper_join_INDUCT THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC))
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `(jn':B->B->B) b c` THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:A->bool`; `e:A`; `mul:A->A->A`; `jn:A->A->A`;
                 `R:A->A->bool`; `u:A`; `(r:A->real) u`;
                 `\(x:A) (p:real). ?b. (b:B) IN M' /\ (f:B->A) b = x /\
                                       (v:B->real) b = p`;
                 `tr_tensor_tropical_upper_join (M:A->bool) jn r`]
    TR_TENSOR_TROPICAL_COMPATIBLE_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_tropical_constraints; tr_tensor_tropical_consistent] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_tropical_upper_join_RULES];
      EXISTS_TAC `e':B` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[tr_tensor_tropical_upper_join_RULES];
      ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_TROPICAL_UPPER_JOIN_MUL];
      ASM_SMT_TAC[tr_tensor_tropical_upper_join_RULES];
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)
          (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
      USE_THEN "move" (MP_TAC o SPECL [`y:A`; `q:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(S:B->B->bool) b c` ASSUME_TAC THENL
       [USE_THEN "tr" MATCH_MP_TAC THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SMT_TAC[]];
    ASM_SMT_TAC[tr_tensor_tropical_upper_join_RULES]]);;
