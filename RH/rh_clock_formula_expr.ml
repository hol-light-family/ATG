(* ========================================================================= *)
(* Operator formulas for the clock: trees of integer diagonal blocks,        *)
(* letter blocks, sums and products, their matrix interpretation, costs      *)
(* (leaves, mass, degree), the forcing witness and homogeneity with the      *)
(* scaling lemma. Also the matrices over a ring that need not be             *)
(* commutative, used by all clock files.                                     *)
(*                                                                           *)
(* Rings. The coefficient ring need not be commutative (the clock uses       *)
(* rings of endomorphisms). The rings of Library/ringtheory.ml are           *)
(* commutative, so it is an sring r:R sring of FLT/srings.ml (rings          *)
(* with 1 that need not be commutative: sring_carrier, sring_add,            *)
(* sring_mul, ...).                                                          *)
(*                                                                           *)
(* Matrices. A matrix is a function M:C->C->R on a finite cell set           *)
(* c:C->bool, in the style of Library/rmatrix.ml: the set of matrices        *)
(* rh_clock_matrix r c is the EXTENSIONAL functions with entries in the      *)
(* carrier (cartesian_product), and the operations rh_clock_matrix_zero,     *)
(* _one, _neg, _add, _mul (sum over c with sring_sum), _diagonal, _single    *)
(* (one entry x at i j, zero elsewhere), _smul (left scalar multiplication   *)
(* by a ring element) are built with RESTRICTION. rh_clock_matrix_sring r c  *)
(* is the matrix ring as an sring (RH_CLOCK_MATRIX_SRING, for finite c), so  *)
(* the sring library applies to it.                                          *)
(*                                                                           *)
(* Formulas. The formulas are the polymorphic type (C,L)rh_clock_expr with   *)
(* constructors rh_clock_expr_diag z keep (z an integer, keep:C->bool),      *)
(* rh_clock_expr_block i j l, rh_clock_expr_add f g, rh_clock_expr_mul f g.  *)
(* The matrix of f is rh_clock_expr_eval r c TT f (TT for the letter         *)
(* matrices; T is a HOL constant). The costs rh_clock_expr_leaves, _mass,    *)
(* _deg, the forcing witness rh_clock_expr_forces and                        *)
(* rh_clock_expr_homogeneous are defined by recursion (the absolute value    *)
(* of an integer as a number is num_of_int of abs).                          *)
(*                                                                           *)
(* The scaling lemma RH_CLOCK_EXPR_HOMOGENEOUS_EVAL_SCALE is stated for a    *)
(* scalar g in the center of r (sring_center), acting by                     *)
(* rh_clock_matrix_smul. The letter matrices must be matrices over c         *)
(* (entries in the carrier) and c finite.                                    *)
(*                                                                           *)
(* Priority: prioritize_num; integers and ring elements are typed.           *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "FLT/srings.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Matrices over an sring, indexed by a finite set of cells.                 *)
(* ------------------------------------------------------------------------- *)

let rh_clock_matrix = new_definition
 `rh_clock_matrix (r:R sring) (c:C->bool) =
        cartesian_product c (\i. cartesian_product c (\j. sring_carrier r))`;;

let rh_clock_matrix_zero = new_definition
 `rh_clock_matrix_zero (r:R sring) (c:C->bool) =
        RESTRICTION c (\i. RESTRICTION c (\j. sring_0 r))`;;

let rh_clock_matrix_one = new_definition
 `rh_clock_matrix_one (r:R sring) (c:C->bool) =
        RESTRICTION c (\i. RESTRICTION c (\j. if i = j then sring_1 r
                                              else sring_0 r))`;;

let rh_clock_matrix_neg = new_definition
 `rh_clock_matrix_neg (r:R sring) (c:C->bool) (M:C->C->R) =
        RESTRICTION c (\i. RESTRICTION c (\j. sring_neg r (M i j)))`;;

let rh_clock_matrix_add = new_definition
 `rh_clock_matrix_add (r:R sring) (c:C->bool) (M:C->C->R) N =
        RESTRICTION c (\i. RESTRICTION c (\j. sring_add r (M i j) (N i j)))`;;

let rh_clock_matrix_mul = new_definition
 `rh_clock_matrix_mul (r:R sring) (c:C->bool) (M:C->C->R) N =
        RESTRICTION c (\i. RESTRICTION c
          (\j. sring_sum r c (\l. sring_mul r (M i l) (N l j))))`;;

let rh_clock_matrix_diagonal = new_definition
 `rh_clock_matrix_diagonal (r:R sring) (c:C->bool) (d:C->R) =
        RESTRICTION c (\i. RESTRICTION c (\j. if i = j then d i
                                              else sring_0 r))`;;

let rh_clock_matrix_single = new_definition
 `rh_clock_matrix_single (r:R sring) (c:C->bool) (i0:C) (j0:C) (x:R) =
        RESTRICTION c (\i. RESTRICTION c (\j. if i = i0 /\ j = j0 then x
                                              else sring_0 r))`;;

let rh_clock_matrix_smul = new_definition
 `rh_clock_matrix_smul (r:R sring) (c:C->bool) (a:R) (M:C->C->R) =
        RESTRICTION c (\i. RESTRICTION c (\j. sring_mul r a (M i j)))`;;

let rh_clock_matrix_sring = new_definition
 `rh_clock_matrix_sring (r:R sring) (c:C->bool) =
        sring(rh_clock_matrix r c,rh_clock_matrix_zero r c,
              rh_clock_matrix_one r c,rh_clock_matrix_neg r c,
              rh_clock_matrix_add r c,rh_clock_matrix_mul r c)`;;

let RH_CLOCK_MATRIX_IN = prove
 (`!(r:R sring) (c:C->bool) M.
        M IN rh_clock_matrix r c <=>
        (!i j. i IN c /\ j IN c ==> M i j IN sring_carrier r) /\
        (!i. ~(i IN c) ==> M i = ARB) /\
        (!i j. i IN c /\ ~(j IN c) ==> M i j = ARB)`,
  REWRITE_TAC[rh_clock_matrix; cartesian_product; IN_ELIM_THM;
    REWRITE_RULE[IN] IN_EXTENSIONAL; IN] THEN MESON_TAC[]);;

let RH_CLOCK_MATRIX_RESTR_IN = prove
 (`!(r:R sring) (c:C->bool) f.
        (!i j. i IN c /\ j IN c ==> f i j IN sring_carrier r)
        ==> RESTRICTION c (\i. RESTRICTION c (\j. f i j)) IN rh_clock_matrix r c`,
  SIMP_TAC[RH_CLOCK_MATRIX_IN; RESTRICTION]);;

let RH_CLOCK_MATRIX_EQ = prove
 (`!(r:R sring) (c:C->bool) M N.
        M IN rh_clock_matrix r c /\ N IN rh_clock_matrix r c
        ==> (M = N <=> !i j. i IN c /\ j IN c ==> M i j = N i j)`,
  ASM_SMT_TAC[RH_CLOCK_MATRIX_IN; FUN_EQ_THM]);;

let RH_CLOCK_MATRIX_OPS_IN = prove
 (`!(r:R sring) (c:C->bool) M N.
        rh_clock_matrix_zero r c IN rh_clock_matrix r c /\
        rh_clock_matrix_one r c IN rh_clock_matrix r c /\
        rh_clock_matrix_mul r c M N IN rh_clock_matrix r c /\
        (M IN rh_clock_matrix r c
         ==> rh_clock_matrix_neg r c M IN rh_clock_matrix r c) /\
        (M IN rh_clock_matrix r c /\ N IN rh_clock_matrix r c
         ==> rh_clock_matrix_add r c M N IN rh_clock_matrix r c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_clock_matrix_zero; rh_clock_matrix_one; rh_clock_matrix_neg;
              rh_clock_matrix_add; rh_clock_matrix_mul] THEN
  REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN
  MATCH_MP_TAC RH_CLOCK_MATRIX_RESTR_IN THEN
  ASM_SMT_TAC[SRING_0; SRING_1; SRING_SUM; RH_CLOCK_MATRIX_IN; SRING_NEG; SRING_ADD]);;

let RH_CLOCK_MATRIX_APPLY = prove
 (`!(r:R sring) (c:C->bool) M N i j.
        i IN c /\ j IN c
        ==> rh_clock_matrix_zero r c i j = sring_0 r /\
            rh_clock_matrix_one r c i j =
              (if i = j then sring_1 r else sring_0 r) /\
            rh_clock_matrix_neg r c M i j = sring_neg r (M i j) /\
            rh_clock_matrix_add r c M N i j = sring_add r (M i j) (N i j) /\
            rh_clock_matrix_mul r c M N i j =
              sring_sum r c (\l. sring_mul r (M i l) (N l j))`,
  SIMP_TAC[rh_clock_matrix_zero; rh_clock_matrix_one; rh_clock_matrix_neg;
           rh_clock_matrix_add; rh_clock_matrix_mul; RESTRICTION]);;

let RH_CLOCK_MATRIX_SRING = prove
 (`!(r:R sring) (c:C->bool).
        FINITE c
        ==> sring_carrier(rh_clock_matrix_sring r c) = rh_clock_matrix r c /\
            sring_0(rh_clock_matrix_sring r c) = rh_clock_matrix_zero r c /\
            sring_1(rh_clock_matrix_sring r c) = rh_clock_matrix_one r c /\
            sring_neg(rh_clock_matrix_sring r c) = rh_clock_matrix_neg r c /\
            sring_add(rh_clock_matrix_sring r c) = rh_clock_matrix_add r c /\
            sring_mul(rh_clock_matrix_sring r c) = rh_clock_matrix_mul r c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl rh_clock_matrix_sring)))))
   (CONJUNCT2 sring_tybij)))) THEN
  REWRITE_TAC[GSYM rh_clock_matrix_sring] THEN ANTS_TAC THENL
   [ALL_TAC;
    SIMP_TAC[sring_carrier; sring_0; sring_1; sring_neg; sring_add;
             sring_mul]] THEN
  SIMP_TAC[RH_CLOCK_MATRIX_OPS_IN] THEN
  SUBGOAL_THEN
   `!M N. M IN rh_clock_matrix r c /\ N IN rh_clock_matrix r c
          ==> (M = N <=> !i j. i IN c /\ j IN c ==> (M:C->C->R) i j = N i j)`
  (fun th -> SIMP_TAC[th; RH_CLOCK_MATRIX_OPS_IN]) THENL
   [REWRITE_TAC[RH_CLOCK_MATRIX_EQ]; ALL_TAC] THEN
  SIMP_TAC[RH_CLOCK_MATRIX_APPLY] THEN
  REWRITE_TAC[RH_CLOCK_MATRIX_IN] THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THENL
   [MATCH_MP_TAC SRING_ADD_SYM THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC SRING_ADD_ASSOC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC SRING_ADD_LZERO THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC SRING_ADD_LNEG THEN ASM_SIMP_TAC[];
    TRANS_TAC EQ_TRANS
     `sring_sum r c (\a. sring_sum r c
        (\b. sring_mul r ((x:C->C->R) i a)
               (sring_mul r ((y:C->C->R) a b) ((z:C->C->R) b j))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SRING_SUM_EQ THEN X_GEN_TAC `a:C` THEN
     ASM_SMT_TAC[RH_CLOCK_MATRIX_APPLY; SRING_SUM_LMUL; SRING_MUL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `sring_sum r c (\b. sring_sum r c
        (\a. sring_mul r (sring_mul r ((x:C->C->R) i a) ((y:C->C->R) a b))
                          ((z:C->C->R) b j)))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) SRING_SUM_SWAP o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[SRING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SMT_TAC[SRING_SUM_EQ; SRING_MUL_ASSOC];
      MATCH_MP_TAC SRING_SUM_EQ THEN X_GEN_TAC `b:C` THEN
      ASM_SMT_TAC[RH_CLOCK_MATRIX_APPLY; SRING_SUM_RMUL; SRING_MUL]];
    TRANS_TAC EQ_TRANS
     `sring_sum r c (\l. if l = i then (x:C->C->R) i j else sring_0 r)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SRING_SUM_EQ THEN X_GEN_TAC `l:C` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RH_CLOCK_MATRIX_APPLY] THEN
      ASM_SMT_TAC[SRING_MUL_LID; SRING_MUL_LZERO];
      ASM_SIMP_TAC[SRING_SUM_DELTA]];
    TRANS_TAC EQ_TRANS
     `sring_sum r c (\l. if l = j then (x:C->C->R) i j else sring_0 r)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SRING_SUM_EQ THEN X_GEN_TAC `l:C` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RH_CLOCK_MATRIX_APPLY] THEN
      ASM_SMT_TAC[SRING_MUL_RID; SRING_MUL_RZERO];
      ASM_SIMP_TAC[SRING_SUM_DELTA]];
    ASM_SMT_TAC[SRING_SUM_EQ; RH_CLOCK_MATRIX_APPLY; SRING_ADD_LDISTRIB; SRING_SUM_ADD;
      SRING_MUL];
    ASM_SMT_TAC[SRING_SUM_EQ; RH_CLOCK_MATRIX_APPLY; SRING_ADD_RDISTRIB; SRING_SUM_ADD;
      SRING_MUL]]);;

let RH_CLOCK_MATRIX_DIAGONAL = prove
 (`!(r:R sring) (c:C->bool) d.
        (!i. i IN c ==> d i IN sring_carrier r)
        ==> rh_clock_matrix_diagonal r c d IN rh_clock_matrix r c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_clock_matrix_diagonal] THEN
  MATCH_MP_TAC RH_CLOCK_MATRIX_RESTR_IN THEN ASM_SMT_TAC[SRING_0]);;

let RH_CLOCK_MATRIX_SINGLE = prove
 (`!(r:R sring) (c:C->bool) i j x.
        x IN sring_carrier r
        ==> rh_clock_matrix_single r c i j x IN rh_clock_matrix r c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_clock_matrix_single] THEN
  MATCH_MP_TAC RH_CLOCK_MATRIX_RESTR_IN THEN ASM_SMT_TAC[SRING_0]);;

let RH_CLOCK_MATRIX_SMUL = prove
 (`!(r:R sring) (c:C->bool) a M.
        a IN sring_carrier r /\ M IN rh_clock_matrix r c
        ==> rh_clock_matrix_smul r c a M IN rh_clock_matrix r c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_clock_matrix_smul] THEN
  MATCH_MP_TAC RH_CLOCK_MATRIX_RESTR_IN THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RH_CLOCK_MATRIX_IN]) THEN
  ASM_SIMP_TAC[SRING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Formulas.                                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_clock_expr_INDUCT,rh_clock_expr_RECURSION = define_type
 "rh_clock_expr = rh_clock_expr_diag int (C->bool)
                | rh_clock_expr_block C C L
                | rh_clock_expr_add rh_clock_expr rh_clock_expr
                | rh_clock_expr_mul rh_clock_expr rh_clock_expr";;

let rh_clock_expr_eval = define
 `(rh_clock_expr_eval (r:R sring) (c:C->bool) (TT:L->C->C->R)
                      (rh_clock_expr_diag z keep) =
     rh_clock_matrix_diagonal r c
       (\i. if keep i then sring_of_int r z else sring_0 r)) /\
  (rh_clock_expr_eval r c TT (rh_clock_expr_block i j l) =
     rh_clock_matrix_single r c i j (TT l i j)) /\
  (rh_clock_expr_eval r c TT (rh_clock_expr_add f g) =
     rh_clock_matrix_add r c (rh_clock_expr_eval r c TT f)
                             (rh_clock_expr_eval r c TT g)) /\
  (rh_clock_expr_eval r c TT (rh_clock_expr_mul f g) =
     rh_clock_matrix_mul r c (rh_clock_expr_eval r c TT f)
                             (rh_clock_expr_eval r c TT g))`;;

let rh_clock_expr_leaves = define
 `(rh_clock_expr_leaves (rh_clock_expr_diag z (keep:C->bool):(C,L)rh_clock_expr)
     = 0) /\
  (rh_clock_expr_leaves (rh_clock_expr_block (i:C) j (l:L)) = 1) /\
  (rh_clock_expr_leaves (rh_clock_expr_add f g) =
     rh_clock_expr_leaves f + rh_clock_expr_leaves g) /\
  (rh_clock_expr_leaves (rh_clock_expr_mul f g) =
     rh_clock_expr_leaves f + rh_clock_expr_leaves g)`;;

let rh_clock_expr_mass = define
 `(rh_clock_expr_mass (rh_clock_expr_diag z (keep:C->bool):(C,L)rh_clock_expr)
     = MAX 1 (num_of_int(abs z))) /\
  (rh_clock_expr_mass (rh_clock_expr_block (i:C) j (l:L)) = 1) /\
  (rh_clock_expr_mass (rh_clock_expr_add f g) =
     rh_clock_expr_mass f + rh_clock_expr_mass g) /\
  (rh_clock_expr_mass (rh_clock_expr_mul f g) =
     rh_clock_expr_mass f * rh_clock_expr_mass g)`;;

let rh_clock_expr_deg = define
 `(rh_clock_expr_deg (w:L->num) (rh_clock_expr_diag z (keep:C->bool)) = 0) /\
  (rh_clock_expr_deg w (rh_clock_expr_block i j l) = w l) /\
  (rh_clock_expr_deg w (rh_clock_expr_add f g) =
     MAX (rh_clock_expr_deg w f) (rh_clock_expr_deg w g)) /\
  (rh_clock_expr_deg w (rh_clock_expr_mul f g) =
     rh_clock_expr_deg w f + rh_clock_expr_deg w g)`;;

let rh_clock_expr_forces = define
 `(rh_clock_expr_forces (P:C->C->L->bool) (rh_clock_expr_diag z keep) <=>
     z = &0) /\
  (rh_clock_expr_forces P (rh_clock_expr_block i j l) <=> P i j l) /\
  (rh_clock_expr_forces P (rh_clock_expr_add f g) <=>
     rh_clock_expr_forces P f /\ rh_clock_expr_forces P g) /\
  (rh_clock_expr_forces P (rh_clock_expr_mul f g) <=>
     rh_clock_expr_forces P f \/ rh_clock_expr_forces P g)`;;

let rh_clock_expr_homogeneous = define
 `(rh_clock_expr_homogeneous (w:L->num)
     (rh_clock_expr_diag z (keep:C->bool)) n <=> z = &0 \/ n = 0) /\
  (rh_clock_expr_homogeneous w (rh_clock_expr_block i j l) n <=> w l = n) /\
  (rh_clock_expr_homogeneous w (rh_clock_expr_add f g) n <=>
     rh_clock_expr_homogeneous w f n /\ rh_clock_expr_homogeneous w g n) /\
  (rh_clock_expr_homogeneous w (rh_clock_expr_mul f g) n <=>
     ?n1 n2. n1 + n2 = n /\ rh_clock_expr_homogeneous w f n1 /\
             rh_clock_expr_homogeneous w g n2)`;;

(* ------------------------------------------------------------------------- *)
(* The mass is positive, the evaluation is a matrix, the scaling lemma.      *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_MATRIX_EQ_ENTRIES = prove
 (`!(r:R sring) (c:C->bool) M N.
        M IN rh_clock_matrix r c /\ N IN rh_clock_matrix r c /\
        (!i j. i IN c /\ j IN c ==> M i j = N i j)
        ==> M = N`,
  SMT_TAC[RH_CLOCK_MATRIX_EQ]);;

let RH_CLOCK_MATRIX_SINGLE_GEN = prove
 (`!(r:R sring) (c:C->bool) i j x.
        (i IN c /\ j IN c ==> x IN sring_carrier r)
        ==> rh_clock_matrix_single r c i j x IN rh_clock_matrix r c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_clock_matrix_single] THEN
  MATCH_MP_TAC RH_CLOCK_MATRIX_RESTR_IN THEN
  ASM_SMT_TAC[SRING_0]);;

let RH_CLOCK_MATRIX_SMUL_APPLY = prove
 (`!(r:R sring) (c:C->bool) a M d i0 j0 (x:R) i j.
        i IN c /\ j IN c
        ==> rh_clock_matrix_smul r c a M i j = sring_mul r a (M i j) /\
            rh_clock_matrix_diagonal r c d i j =
              (if i = j then d i else sring_0 r) /\
            rh_clock_matrix_single r c i0 j0 x i j =
              (if i = i0 /\ j = j0 then x else sring_0 r)`,
  SIMP_TAC[rh_clock_matrix_smul; rh_clock_matrix_diagonal;
           rh_clock_matrix_single; RESTRICTION]);;

let RH_CLOCK_SRING_POW_CENTER = prove
 (`!(r:R sring) g n. g IN sring_center r ==> sring_pow r g n IN sring_center r`,
  REPEAT STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SMT_TAC[sring_pow; SUBSRING_SRING_CENTER; subsring_of]);;

let RH_CLOCK_SRING_CENTRAL_MUL = prove
 (`!(r:R sring) a1 a2 x y.
        a1 IN sring_carrier r /\ a2 IN sring_center r /\
        x IN sring_carrier r /\ y IN sring_carrier r
        ==> sring_mul r (sring_mul r a1 x) (sring_mul r a2 y) =
            sring_mul r (sring_mul r a1 a2) (sring_mul r x y)`,
  ASM_SMT_TAC[IN_SRING_CENTER; SRING_MUL_ASSOC; SRING_MUL]);;

let RH_CLOCK_EXPR_MASS_POS = prove
 (`!f:(C,L)rh_clock_expr. 0 < rh_clock_expr_mass f`,
  MATCH_MP_TAC rh_clock_expr_INDUCT THEN
  ASM_SMT_TAC[rh_clock_expr_mass; LT_MULT]);;

let RH_CLOCK_EXPR_EVAL = prove
 (`!(r:R sring) (c:C->bool) (TT:L->C->C->R) f.
        FINITE c /\ (!l. TT l IN rh_clock_matrix r c)
        ==> rh_clock_expr_eval r c TT f IN rh_clock_matrix r c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`f:(C,L)rh_clock_expr`,`f:(C,L)rh_clock_expr`) THEN
  MATCH_MP_TAC rh_clock_expr_INDUCT THEN SIMP_TAC[rh_clock_expr_eval;
    RH_CLOCK_MATRIX_OPS_IN] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_CLOCK_MATRIX_DIAGONAL; SRING_OF_INT; SRING_0];
    MAP_EVERY X_GEN_TAC [`i:C`; `j:C`; `l:L`] THEN
    REWRITE_TAC[rh_clock_matrix_single] THEN
    MATCH_MP_TAC RH_CLOCK_MATRIX_RESTR_IN THEN
    ASM_SMT_TAC[SRING_0; RH_CLOCK_MATRIX_IN]]);;

let RH_CLOCK_EXPR_HOMOGENEOUS_EVAL_SCALE = prove
 (`!(r:R sring) (c:C->bool) (w:L->num) (f:(C,L)rh_clock_expr) n TT g.
        FINITE c /\ g IN sring_center r /\
        (!l. TT l IN rh_clock_matrix r c) /\
        rh_clock_expr_homogeneous w f n
        ==> rh_clock_expr_eval r c
              (\l. rh_clock_matrix_smul r c (sring_pow r g (w l)) (TT l)) f =
            rh_clock_matrix_smul r c (sring_pow r g n)
              (rh_clock_expr_eval r c TT f)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!(g:R) k. g IN sring_center r ==> sring_pow r g k IN sring_carrier r`
  ASSUME_TAC THENL
   [MESON_TAC[SRING_POW; SRING_CENTER_SUBSET_CARRIER; SUBSET]; ALL_TAC] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`g:R`; `TT:L->C->C->R`; `n:num`; `f:(C,L)rh_clock_expr`] THEN
  MATCH_MP_TAC rh_clock_expr_INDUCT THEN
  REWRITE_TAC[rh_clock_expr_eval; rh_clock_expr_homogeneous] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:int`; `keep:C->bool`; `n:num`; `TT:L->C->C->R`;
                         `g:R`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    MATCH_MP_TAC(ISPECL [`r:R sring`; `c:C->bool`] RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_CLOCK_MATRIX_DIAGONAL; SRING_OF_INT; SRING_0];
      ASM_SMT_TAC[RH_CLOCK_MATRIX_SMUL; RH_CLOCK_MATRIX_DIAGONAL; SRING_OF_INT; SRING_0];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RH_CLOCK_MATRIX_SMUL_APPLY] THEN
      ASM_SMT_TAC[SRING_OF_INT_0; SRING_MUL_RZERO];
      ASM_SMT_TAC[RH_CLOCK_MATRIX_DIAGONAL; SRING_OF_INT; SRING_0];
      ASM_SMT_TAC[RH_CLOCK_MATRIX_SMUL; RH_CLOCK_MATRIX_DIAGONAL; SRING_OF_INT; SRING_0];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RH_CLOCK_MATRIX_SMUL_APPLY] THEN
      ASM_SMT_TAC[sring_pow; SRING_MUL_LID;
        SRING_OF_INT; SRING_0]];
    MAP_EVERY X_GEN_TAC [`i0:C`; `j0:C`; `l:L`; `n:num`; `TT:L->C->C->R`;
                         `g:R`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
    SUBGOAL_THEN `!i j. i IN c /\ j IN c ==> (TT:L->C->C->R) l i j IN sring_carrier r`
    ASSUME_TAC THENL [ASM_SMT_TAC[RH_CLOCK_MATRIX_IN]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`r:R sring`; `c:C->bool`] RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_CLOCK_MATRIX_SINGLE_GEN; RH_CLOCK_MATRIX_SMUL_APPLY; SRING_MUL];
      ASM_SMT_TAC[RH_CLOCK_MATRIX_SMUL; RH_CLOCK_MATRIX_SINGLE_GEN];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RH_CLOCK_MATRIX_SMUL_APPLY] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
        ASM_SIMP_TAC[RH_CLOCK_MATRIX_SMUL_APPLY];
        ASM_SIMP_TAC[SRING_MUL_RZERO]]];
    MAP_EVERY X_GEN_TAC [`f1:(C,L)rh_clock_expr`; `f2:(C,L)rh_clock_expr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih1") (LABEL_TAC "ih2")) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "ih1" (MP_TAC o SPECL [`n:num`; `TT:L->C->C->R`; `g:R`]) THEN
    REMOVE_THEN "ih2" (MP_TAC o SPECL [`n:num`; `TT:L->C->C->R`; `g:R`]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC(ISPECL [`r:R sring`; `c:C->bool`] RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_OPS_IN; RH_CLOCK_MATRIX_SMUL; RH_CLOCK_EXPR_EVAL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_SMUL_APPLY; RH_CLOCK_MATRIX_APPLY] THEN
    ASM_SMT_TAC[SRING_ADD_LDISTRIB; RH_CLOCK_MATRIX_IN; RH_CLOCK_EXPR_EVAL];
    MAP_EVERY X_GEN_TAC [`f1:(C,L)rh_clock_expr`; `f2:(C,L)rh_clock_expr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih1") (LABEL_TAC "ih2")) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n1:num`
       (X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC))))) THEN
    SUBGOAL_THEN `(g:R) IN sring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[SRING_CENTER_SUBSET_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `!k. sring_pow r (g:R) k IN sring_center r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RH_CLOCK_SRING_POW_CENTER]; ALL_TAC] THEN
    REMOVE_THEN "ih1" (MP_TAC o SPECL [`n1:num`; `TT:L->C->C->R`; `g:R`]) THEN
    REMOVE_THEN "ih2" (MP_TAC o SPECL [`n2:num`; `TT:L->C->C->R`; `g:R`]) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `!(h:(C,L)rh_clock_expr) i j. i IN c /\ j IN c ==>
      rh_clock_expr_eval (r:R sring) c (TT:L->C->C->R) h i j IN sring_carrier r`
    ASSUME_TAC THENL [ASM_SMT_TAC[RH_CLOCK_MATRIX_IN; RH_CLOCK_EXPR_EVAL]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`r:R sring`; `c:C->bool`] RH_CLOCK_MATRIX_EQ_ENTRIES) THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_OPS_IN; RH_CLOCK_MATRIX_SMUL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RH_CLOCK_MATRIX_SMUL_APPLY; RH_CLOCK_MATRIX_APPLY] THEN
    ASM_SMT_TAC[SRING_SUM_EQ; SRING_POW_ADD;
      RH_CLOCK_SRING_CENTRAL_MUL; SRING_SUM_LMUL; SRING_MUL]]);;
