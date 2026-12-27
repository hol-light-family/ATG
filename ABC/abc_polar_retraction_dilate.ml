(* ========================================================================= *)
(* Dilating a linear-form retraction mod p by a power t = p^e: from a        *)
(* retraction through d with caps q one through any D with D DIV p^e <= d    *)
(* with caps q p^e (ABC_POLAR_LINE_RETRACTION_DILATE), using a left inverse  *)
(* b of A, the split embedding psi(x) = x + b^t (y - A^t x) and the digit    *)
(* splice of ABC/abc_polar_retraction_digit.ml.                              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - As in ABC/abc_polar_retraction.ml. The integers mod p are               *)
(*   integer_mod_ring p; the matrices A, b have values in its carrier; the   *)
(*   exponent is e.                                                          *)
(* - ABC_POLAR_LIN_FORM_HOMOG: the weight is the constant function \i. w.    *)
(* - The split, on the variable set IMAGE INL II UNION IMAGE INR JJ (the     *)
(*   two sorts of variables x and y; functions on it by tr_sum_elim):        *)
(*   abc_polar_dilate_pi k vI A (pi: it sends X (INL i) to X i and           *)
(*   X (INR j) to abc_polar_lin_form k vI A j),                              *)
(*   abc_polar_dilate_error k vI vJ A j (the error y j - sum of A i j        *)
(*   times x i, written with X (INR j) and X (INL i)) and                    *)
(*   abc_polar_dilate_psi k vI vJ A b (psi).                                 *)
(* - ABC_POLAR_DILATE_FROBENIUS: f to the power p^e is                       *)
(*   abc_polar_digit_expand over integer_mod_ring p (via                     *)
(*   ABC_POLAR_DILATE_FERMAT). The construction itself is                    *)
(*   ABC_POLAR_DILATE_GEN, over any ring k and any t > 0 with that           *)
(*   Frobenius identity as a hypothesis; it names the dilated retraction     *)
(*   (splice after psi, with L after pi as high rule).                       *)
(* - Helpers: ABC_POLAR_DILATE_HOM_CLAUSES and _HOM_SUM (a ring homomorphism *)
(*   between polynomial rings over k on 1, sums, differences, products,      *)
(*   powers and ring_sum, in terms of poly_add, poly_mul ..) and             *)
(*   ABC_POLAR_DILATE_DELTA_ALG (the delta identity of a left inverse in     *)
(*   any ring, the core of ABC_POLAR_DILATE_FORM_ALG).                       *)
(* Priority: num.                                                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_homogeneous.ml";;
needs "ABC/abc_polar_retraction.ml";;
needs "ABC/abc_polar_retraction_digit.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_polar_dilate_pi = new_definition
 `abc_polar_dilate_pi (k:K ring) (vI:A->bool) (A:A->B->K) =
        poly_extend (k,poly_ring k vI) (poly_const k)
          (tr_sum_elim (poly_var k) (abc_polar_lin_form k vI A))`;;

let abc_polar_dilate_error = new_definition
 `abc_polar_dilate_error (k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K)
                         (j:B) =
        poly_sub k (poly_var k (INR j))
          (ring_sum (poly_ring k (IMAGE INL vI UNION IMAGE INR vJ)) vI
             (\i. poly_mul k (poly_const k (A i j)) (poly_var k (INL i))))`;;

let abc_polar_dilate_psi = new_definition
 `abc_polar_dilate_psi (k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K)
                       (b:B->A->K) =
        poly_extend (k,poly_ring k (IMAGE INL vI UNION IMAGE INR vJ))
          (poly_const k)
          (\i. poly_add k (poly_var k (INL i))
                 (ring_sum (poly_ring k (IMAGE INL vI UNION IMAGE INR vJ)) vJ
                    (\j. poly_mul k (poly_const k (b j i))
                           (abc_polar_dilate_error k vI vJ A j))))`;;

let ABC_POLAR_LIN_FORM_HOMOG = prove
 (`!(k:K ring) (vI:A->bool) (A:A->B->K) j w.
        FINITE vI /\ (!i. i IN vI ==> A i j IN ring_carrier k)
        ==> abc_is_weighted_homogeneous k (\i. w)
              (abc_polar_lin_form k vI A j) w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_lin_form] THEN
  MATCH_MP_TAC ABC_IS_WEIGHTED_HOMOGENEOUS_SUM THEN
  X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED] THEN
  ASM_SMT_TAC[ABC_HOMOGENEOUS_SMUL; POLY_VAR; ABC_IS_WEIGHTED_HOMOGENEOUS_VAR]);;

let ABC_POLAR_DILATE_IN_VARS = prove
 (`!(vI:A->bool) (vJ:B->bool) i j.
        (INL i IN IMAGE INL vI UNION IMAGE INR vJ <=> i IN vI) /\
        (INR j IN IMAGE INL vI UNION IMAGE INR vJ <=> j IN vJ)`,
  REWRITE_TAC[IN_UNION; IN_IMAGE; sum_DISTINCT; sum_INJECTIVE] THEN
  MESON_TAC[]);;

let ABC_POLAR_DILATE_POLY_RING_SUB = prove
 (`!(r:A ring) (s:V->bool). ring_sub(poly_ring r s) = poly_sub r`,
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let ABC_POLAR_DILATE_LIN_FORM_IN = prove
 (`!(k:K ring) (vI:A->bool) (A:A->B->K) j.
        abc_polar_lin_form k vI A j IN ring_carrier(poly_ring k vI)`,
  REWRITE_TAC[abc_polar_lin_form; RING_SUM]);;

let ABC_POLAR_DILATE_PI_HOM = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K).
        ring_homomorphism
          (poly_ring k (IMAGE INL vI UNION IMAGE INR vJ),poly_ring k vI)
          (abc_polar_dilate_pi k vI A)`,
  ASM_SIMP_TAC[abc_polar_dilate_pi; RING_HOMOMORPHISM_POLY_EXTEND;
    RING_HOMOMORPHISM_POLY_CONST; FORALL_IN_UNION; FORALL_IN_IMAGE; tr_sum_elim; POLY_VAR;
    ABC_POLAR_DILATE_LIN_FORM_IN]);;

let ABC_POLAR_DILATE_PI_CONST = prove
 (`!(k:K ring) (vI:A->bool) (A:A->B->K) c.
        c IN ring_carrier k
        ==> abc_polar_dilate_pi k vI A (poly_const k c) = poly_const k c`,
  SIMP_TAC[abc_polar_dilate_pi; POLY_EXTEND_CONST;
           RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_POLAR_DILATE_PI_VAR = prove
 (`!(k:K ring) (vI:A->bool) (A:A->B->K).
        (!i. i IN vI
             ==> abc_polar_dilate_pi k vI A (poly_var k (INL i)) =
                 poly_var k i) /\
        (!j. abc_polar_dilate_pi k vI A (poly_var k (INR j)) =
             abc_polar_lin_form k vI A j)`,
  ASM_SIMP_TAC[abc_polar_dilate_pi; POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST;
    tr_sum_elim; POLY_VAR; ABC_POLAR_DILATE_LIN_FORM_IN]);;

let ABC_POLAR_DILATE_ERROR_IN = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K) j.
        j IN vJ
        ==> abc_polar_dilate_error k vI vJ A j IN
            ring_carrier(poly_ring k (IMAGE INL vI UNION IMAGE INR vJ))`,
  ASM_SMT_TAC[abc_polar_dilate_error; ABC_POLAR_POLY_CLOSED; RING_SUM;
    ABC_POLAR_DILATE_IN_VARS]);;

let ABC_POLAR_DILATE_HOM_CLAUSES = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) f.
        ring_homomorphism(poly_ring k vs,poly_ring k ws) f
        ==> f (poly_1 k) = poly_1 k /\
            (!x. x IN ring_carrier(poly_ring k vs)
                 ==> f x IN ring_carrier(poly_ring k ws)) /\
            (!x y. x IN ring_carrier(poly_ring k vs) /\
                   y IN ring_carrier(poly_ring k vs)
                   ==> f (poly_add k x y) = poly_add k (f x) (f y) /\
                       f (poly_sub k x y) = poly_sub k (f x) (f y) /\
                       f (poly_mul k x y) = poly_mul k (f x) (f y)) /\
            (!x n. x IN ring_carrier(poly_ring k vs)
                   ==> f (ring_pow (poly_ring k vs) x n) =
                       ring_pow (poly_ring k ws) (f x) n)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB;
    RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; ABC_POLAR_POLY_RING_1;
    ABC_POLAR_POLY_RING_ADD; ABC_POLAR_POLY_RING_MUL; ABC_POLAR_DILATE_POLY_RING_SUB;
    RING_HOMOMORPHISM_IN_CARRIER]);;

let ABC_POLAR_DILATE_HOM_SUM = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) f (h:Z->(V->num)->K) s.
        ring_homomorphism(poly_ring k vs,poly_ring k ws) f /\ FINITE s /\
        (!i. i IN s ==> h i IN ring_carrier(poly_ring k vs))
        ==> f (ring_sum (poly_ring k vs) s h) =
            ring_sum (poly_ring k ws) s (\i. f (h i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (INST_TYPE [`:Z`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
  ASM_SIMP_TAC[o_DEF]);;

let ABC_POLAR_DILATE_PI_SUM_FORM = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K) j.
        FINITE vI /\ (!i. i IN vI ==> A i j IN ring_carrier k)
        ==> abc_polar_dilate_pi k vI A
              (ring_sum (poly_ring k (IMAGE INL vI UNION IMAGE INR vJ)) vI
                 (\i. poly_mul k (poly_const k (A i j)) (poly_var k (INL i)))) =
            abc_polar_lin_form k vI A j`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL ABC_POLAR_DILATE_PI_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_DILATE_HOM_CLAUSES) THEN
  ASM_SIMP_TAC[ABC_POLAR_DILATE_HOM_SUM; ABC_POLAR_POLY_CLOSED; POLY_CONST;
    ABC_POLAR_DILATE_IN_VARS] THEN
  ASM_SMT_TAC[abc_polar_lin_form; RING_SUM_EQ; POLY_VAR; POLY_CONST; ABC_POLAR_DILATE_IN_VARS;
    ABC_POLAR_DILATE_PI_CONST; ABC_POLAR_DILATE_PI_VAR]);;

let ABC_POLAR_DILATE_PI_ERROR = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K) j.
        FINITE vI /\ j IN vJ /\ (!i. i IN vI ==> A i j IN ring_carrier k)
        ==> abc_polar_dilate_pi k vI A (abc_polar_dilate_error k vI vJ A j) =
            poly_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_POLAR_DILATE_PI_HOM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  REWRITE_TAC[ABC_POLAR_DILATE_POLY_RING_SUB] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[abc_polar_dilate_error; POLY_VAR; RING_SUM; ABC_POLAR_DILATE_IN_VARS;
    ABC_POLAR_DILATE_PI_VAR; ABC_POLAR_DILATE_PI_SUM_FORM] THEN
  ASM_SMT_TAC[ABC_POLAR_DILATE_POLY_RING_SUB; ABC_POLAR_POLY_RING_0; RING_SUB_REFL;
    ABC_POLAR_DILATE_LIN_FORM_IN]);;

let ABC_POLAR_DILATE_ADD_SUB = prove
 (`!(r:R ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_add r x (ring_sub r y x) = y`,
  RING_TAC);;

let ABC_POLAR_DILATE_DELTA_ALG = prove
 (`!(r:R ring) (II:A->bool) (JJ:B->bool) c d (E:B->R) j.
        FINITE II /\ FINITE JJ /\ j IN JJ /\
        (!i l. i IN II /\ l IN JJ
               ==> c i l IN ring_carrier r /\ d l i IN ring_carrier r) /\
        (!l. l IN JJ ==> E l IN ring_carrier r) /\
        (!l. l IN JJ
             ==> ring_sum r II (\i. ring_mul r (d l i) (c i j)) =
                 (if l = j then ring_1 r else ring_0 r))
        ==> ring_sum r II
              (\i. ring_mul r (c i j)
                     (ring_sum r JJ (\l. ring_mul r (d l i) (E l)))) =
            E j`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r JJ (\l:B. ring_mul r
      (ring_sum r II (\i. ring_mul r (d l i) ((c:A->B->R) i j))) (E l))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    TRANS_TAC EQ_TRANS
     `ring_sum r JJ (\l. if l = j then (E:B->R) j else ring_0 r)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA]]] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r II
      (\i. ring_sum r JJ
             (\l:B. ring_mul r ((c:A->B->R) i j) (ring_mul r (d l i) (E l))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_LMUL; RING_MUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `(c:A->B->R) i j`; `(d:B->A->R) l i`; `(E:B->R) l`]
   (RING_RULE `!r a b x:R. ring_mul r a (ring_mul r b x) =
                           ring_mul r (ring_mul r b a) x`)) THEN
  ASM_SIMP_TAC[]);;

let ABC_POLAR_DILATE_FORM_ALG = prove
 (`!(r:R ring) (II:A->bool) (JJ:B->bool) c d (Y:A->R) (Z:B->R) j.
        FINITE II /\ FINITE JJ /\ j IN JJ /\
        (!i l. i IN II /\ l IN JJ
               ==> c i l IN ring_carrier r /\ d l i IN ring_carrier r) /\
        (!i. i IN II ==> Y i IN ring_carrier r) /\
        (!l. l IN JJ ==> Z l IN ring_carrier r) /\
        (!l. l IN JJ
             ==> ring_sum r II (\i. ring_mul r (d l i) (c i j)) =
                 (if l = j then ring_1 r else ring_0 r))
        ==> ring_sum r II
              (\i. ring_mul r (c i j)
                     (ring_add r (Y i)
                        (ring_sum r JJ
                           (\l. ring_mul r (d l i)
                                  (ring_sub r (Z l)
                                     (ring_sum r II
                                        (\i'. ring_mul r (c i' l) (Y i')))))))) =
            Z j`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `E = \l:B. ring_sub r (Z l)
                    (ring_sum r II (\i'. ring_mul r ((c:A->B->R) i' l) (Y i')))` THEN
  SUBGOAL_THEN
   `!l:B. ring_sub r (Z l)
            (ring_sum r II (\i'. ring_mul r ((c:A->B->R) i' l) (Y i'))) =
          (E:B->R) l`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_add r (ring_sum r II (\i. ring_mul r ((c:A->B->R) i j) (Y i)))
               ((E:B->R) j)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL ABC_POLAR_DILATE_DELTA_ALG) THEN
    ASM_SMT_TAC[RING_SUM_ADD; RING_MUL; RING_SUM; RING_SUM_EQ; RING_ADD_LDISTRIB; RING_SUB];
    ASM_SMT_TAC[ABC_POLAR_DILATE_ADD_SUB; RING_SUM]]);;

let ABC_POLAR_DILATE_PSI_VAR_IN = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K) (b:B->A->K) i.
        i IN vI
        ==> poly_add k (poly_var k (INL i))
              (ring_sum (poly_ring k (IMAGE INL vI UNION IMAGE INR vJ)) vJ
                 (\j. poly_mul k (poly_const k (b j i))
                        (abc_polar_dilate_error k vI vJ A j))) IN
            ring_carrier(poly_ring k (IMAGE INL vI UNION IMAGE INR vJ))`,
  SIMP_TAC[ABC_POLAR_POLY_CLOSED; RING_SUM; ABC_POLAR_DILATE_IN_VARS]);;

let ABC_POLAR_DILATE_PSI_HOM = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K) (b:B->A->K).
        ring_homomorphism
          (poly_ring k vI,poly_ring k (IMAGE INL vI UNION IMAGE INR vJ))
          (abc_polar_dilate_psi k vI vJ A b)`,
  ASM_SIMP_TAC[abc_polar_dilate_psi; RING_HOMOMORPHISM_POLY_EXTEND;
    RING_HOMOMORPHISM_POLY_CONST; ABC_POLAR_DILATE_PSI_VAR_IN]);;

let ABC_POLAR_DILATE_PSI_CONST = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K) (b:B->A->K) c.
        c IN ring_carrier k
        ==> abc_polar_dilate_psi k vI vJ A b (poly_const k c) = poly_const k c`,
  SIMP_TAC[abc_polar_dilate_psi; POLY_EXTEND_CONST;
           RING_HOMOMORPHISM_POLY_CONST]);;

let ABC_POLAR_DILATE_PSI_VAR = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K) (b:B->A->K) i.
        i IN vI
        ==> abc_polar_dilate_psi k vI vJ A b (poly_var k i) =
            poly_add k (poly_var k (INL i))
              (ring_sum (poly_ring k (IMAGE INL vI UNION IMAGE INR vJ)) vJ
                 (\j. poly_mul k (poly_const k (b j i))
                        (abc_polar_dilate_error k vI vJ A j)))`,
  ASM_SIMP_TAC[abc_polar_dilate_psi; POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST;
    ABC_POLAR_DILATE_PSI_VAR_IN]);;

let ABC_POLAR_DILATE_PI_PSI_VAR = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K) (b:B->A->K) i.
        FINITE vI /\ FINITE vJ /\ i IN vI /\
        (!i j. i IN vI /\ j IN vJ
               ==> A i j IN ring_carrier k /\ b j i IN ring_carrier k)
        ==> abc_polar_dilate_pi k vI A
              (abc_polar_dilate_psi k vI vJ A b (poly_var k i)) =
            poly_var k i`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL ABC_POLAR_DILATE_PI_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_DILATE_HOM_CLAUSES) THEN
  ASM_SIMP_TAC[ABC_POLAR_DILATE_PSI_VAR; ABC_POLAR_DILATE_HOM_SUM; RING_SUM;
    ABC_POLAR_DILATE_IN_VARS; ABC_POLAR_POLY_CLOSED;
               POLY_CONST; ABC_POLAR_DILATE_ERROR_IN;
               ABC_POLAR_DILATE_PI_VAR] THEN
  REWRITE_TAC[GSYM(ISPECL [`k:K ring`; `vI:A->bool`] ABC_POLAR_POLY_RING_ADD)] THEN
  ASM_SMT_TAC[RING_SUM_EQ_0; ABC_POLAR_POLY_RING_0; POLY_CONST; ABC_POLAR_DILATE_ERROR_IN;
    POLY_MUL_0; ABC_POLAR_DILATE_PI_CONST; ABC_POLAR_DILATE_PI_ERROR; RING_POLYNOMIAL_CONST;
    RING_ADD_RZERO; POLY_VAR]);;

let ABC_POLAR_DILATE_PSI_FORM = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K) (b:B->A->K) j.
        FINITE vI /\ FINITE vJ /\ j IN vJ /\
        (!i j. i IN vI /\ j IN vJ
               ==> A i j IN ring_carrier k /\ b j i IN ring_carrier k) /\
        (!j l. j IN vJ /\ l IN vJ
               ==> ring_sum k vI (\i. ring_mul k (b j i) (A i l)) =
                   (if j = l then ring_1 k else ring_0 k))
        ==> abc_polar_dilate_psi k vI vJ A b (abc_polar_lin_form k vI A j) =
            poly_var k (INR j)`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL ABC_POLAR_DILATE_PSI_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ABC_POLAR_DILATE_HOM_CLAUSES) THEN
  ASM_SIMP_TAC[abc_polar_lin_form; ABC_POLAR_DILATE_HOM_SUM; ABC_POLAR_POLY_CLOSED;
    POLY_CONST] THEN
  MP_TAC(ISPECL [`poly_ring (k:K ring) (IMAGE INL (vI:A->bool) UNION IMAGE INR (vJ:B->bool))`;
                 `vI:A->bool`; `vJ:B->bool`;
                 `\i l. poly_const (k:K ring) ((A:A->B->K) i l):(A+B->num)->K`;
                 `\l i. poly_const (k:K ring) ((b:B->A->K) l i):(A+B->num)->K`;
                 `\i. poly_var (k:K ring) (INL i:A+B)`;
                 `\l. poly_var (k:K ring) (INR l:A+B)`; `j:B`]
    ABC_POLAR_DILATE_FORM_ALG) THEN
  REWRITE_TAC[ABC_POLAR_POLY_RING_MUL;
              ABC_POLAR_POLY_RING_ADD; ABC_POLAR_DILATE_POLY_RING_SUB] THEN
  MATCH_MP_TAC(MESON[] `a /\ (x:X) = y ==> (a ==> y = z) ==> x = z`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[POLY_CONST; POLY_VAR;
      ABC_POLAR_DILATE_PSI_CONST; ABC_POLAR_DILATE_PSI_VAR; abc_polar_dilate_error]] THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_VAR; ABC_POLAR_DILATE_IN_VARS] THEN
  X_GEN_TAC `l:B` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (poly_ring k (IMAGE INL vI UNION IMAGE INR (vJ:B->bool))) vI
      (\i. poly_const k (ring_mul k ((b:B->A->K) l i) ((A:A->B->K) i j)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; POLY_CONST_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\i. ring_mul k ((b:B->A->K) l i) ((A:A->B->K) i j)`;
                `vI:A->bool`]
    (MATCH_MP (INST_TYPE [`:Z`,`:K`] RING_HOMOMORPHISM_SUM)
       (ISPECL [`k:K ring`;
                `IMAGE INL (vI:A->bool) UNION IMAGE INR (vJ:B->bool)`]
          RING_HOMOMORPHISM_POLY_CONST))) THEN
  ASM_SMT_TAC[RING_MUL; o_DEF; poly_1; poly_0; ABC_POLAR_POLY_RING_1;
    ABC_POLAR_POLY_RING_0]);;

let ABC_POLAR_DILATE_PI_HOMOG = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K) w f n.
        FINITE vI /\
        (!i j. i IN vI /\ j IN vJ ==> A i j IN ring_carrier k) /\
        f IN ring_carrier(poly_ring k (IMAGE INL vI UNION IMAGE INR vJ)) /\
        abc_is_weighted_homogeneous k (\x. w) f n
        ==> abc_is_weighted_homogeneous k (\i. w)
              (abc_polar_dilate_pi k vI A f) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_dilate_pi] THEN
  MATCH_MP_TAC ABC_HOMOGENEOUS_BIND1 THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE INL (vI:A->bool) UNION IMAGE INR (vJ:B->bool)`;
    `\x:A+B. (w:num)`] THEN
  ASM_SIMP_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; tr_sum_elim; POLY_VAR;
    ABC_IS_WEIGHTED_HOMOGENEOUS_VAR; ABC_POLAR_DILATE_LIN_FORM_IN;
    ABC_POLAR_LIN_FORM_HOMOG]);;

let ABC_POLAR_DILATE_ERROR_HOMOG = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K) w j.
        j IN vJ /\ (!i. i IN vI ==> A i j IN ring_carrier k)
        ==> abc_is_weighted_homogeneous k (\x. w)
              (abc_polar_dilate_error k vI vJ A j) w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_dilate_error] THEN
  MATCH_MP_TAC ABC_HOMOGENEOUS_SUB THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_VAR];
    MATCH_MP_TAC ABC_IS_WEIGHTED_HOMOGENEOUS_SUM THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_DILATE_IN_VARS] THEN
    MATCH_MP_TAC ABC_HOMOGENEOUS_SMUL THEN
    EXISTS_TAC `IMAGE INL (vI:A->bool) UNION IMAGE INR (vJ:B->bool)` THEN
    ASM_SIMP_TAC[POLY_VAR; ABC_POLAR_DILATE_IN_VARS; ABC_IS_WEIGHTED_HOMOGENEOUS_VAR]]);;

let ABC_POLAR_DILATE_PSI_HOMOG = prove
 (`!(k:K ring) (vI:A->bool) (vJ:B->bool) (A:A->B->K) (b:B->A->K) w f n.
        (!i j. i IN vI /\ j IN vJ
               ==> A i j IN ring_carrier k /\ b j i IN ring_carrier k) /\
        f IN ring_carrier(poly_ring k vI) /\
        abc_is_weighted_homogeneous k (\i. w) f n
        ==> abc_is_weighted_homogeneous k (\x. w)
              (abc_polar_dilate_psi k vI vJ A b f) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_dilate_psi] THEN
  MATCH_MP_TAC ABC_HOMOGENEOUS_BIND1 THEN
  MAP_EVERY EXISTS_TAC [`vI:A->bool`; `\i:A. (w:num)`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABC_POLAR_DILATE_PSI_VAR_IN] THEN
  MATCH_MP_TAC ABC_IS_WEIGHTED_HOMOGENEOUS_ADD THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ABC_IS_WEIGHTED_HOMOGENEOUS_VAR];
    MATCH_MP_TAC ABC_IS_WEIGHTED_HOMOGENEOUS_SUM THEN
    X_GEN_TAC `j:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_POLY_CLOSED; ABC_POLAR_DILATE_ERROR_IN] THEN
    MATCH_MP_TAC ABC_HOMOGENEOUS_SMUL THEN
    EXISTS_TAC `IMAGE INL (vI:A->bool) UNION IMAGE INR (vJ:B->bool)` THEN
    ASM_SIMP_TAC[ABC_POLAR_DILATE_ERROR_IN; ABC_POLAR_DILATE_ERROR_HOMOG]]);;

let ABC_POLAR_DILATE_HOM_LINEAR = prove
 (`!(k:K ring) (vs:V->bool) (ws:W->bool) f.
        ring_homomorphism(poly_ring k vs,poly_ring k ws) f /\
        (!c. c IN ring_carrier k ==> f (poly_const k c) = poly_const k c)
        ==> abc_polar_poly_linear k vs ws f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_polar_poly_linear] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ABC_POLAR_POLY_RING_ADD] o
    MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[ABC_POLAR_POLY_RING_MUL] o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SMT_TAC[POLY_CONST; RING_HOMOMORPHISM_IN_CARRIER]);;

let ABC_POLAR_DILATE_FERMAT = prove
 (`!p e a.
        prime p /\ a IN ring_carrier(integer_mod_ring p)
        ==> ring_pow (integer_mod_ring p) a (p EXP e) = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow (integer_mod_ring p) a p = a` ASSUME_TAC THENL
   [MP_TAC(ISPEC `integer_mod_ring p` FROBENIUS_FIXED) THEN
    ASM_SMT_TAC[INTEGRAL_DOMAIN_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR;
      INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING_CARRIER_REM_EQ];
    ALL_TAC] THEN
  SPEC_TAC(`e:num`,`e:num`) THEN INDUCT_TAC THEN
  ASM_SMT_TAC[EXP; RING_POW_POW]);;

let ABC_POLAR_DILATE_FROBENIUS = prove
 (`!p e (vs:V->bool) f.
        prime p /\ f IN ring_carrier(poly_ring (integer_mod_ring p) vs)
        ==> ring_pow (poly_ring (integer_mod_ring p) vs) f (p EXP e) =
            abc_polar_digit_expand (integer_mod_ring p) vs (p EXP e) f`,
  ASM_SMT_TAC[abc_polar_digit_expand; POLY_EXTEND_UNIQUE; RING_HOMOMORPHISM_POLY_CONST;
    RING_ENDOMORPHISM_FROBENIUS_ITERATE; RING_CHAR_POLY_RING; INTEGER_MOD_RING_CHAR;
    ring_endomorphism; RING_HOMOMORPHISM_POW; ABC_POLAR_DILATE_FERMAT]);;

let ABC_POLAR_DILATE_GEN = prove
 (`!(k:K ring) (II:A->bool) (JJ:B->bool) (A:A->B->K) (b:B->A->K) d q L t D.
        FINITE II /\ FINITE JJ /\ 0 < t /\
        (!i j. i IN II /\ j IN JJ
               ==> A i j IN ring_carrier k /\ b j i IN ring_carrier k) /\
        abc_polar_line_retraction k II JJ A d q L /\
        (!j l. j IN JJ /\ l IN JJ
               ==> ring_sum k II (\i. ring_mul k (b j i) (A i l)) =
                   (if j = l then ring_1 k else ring_0 k)) /\
        (!f. f IN ring_carrier(poly_ring k (IMAGE INL II UNION IMAGE INR JJ))
             ==> ring_pow (poly_ring k (IMAGE INL II UNION IMAGE INR JJ)) f t =
                 abc_polar_digit_expand k (IMAGE INL II UNION IMAGE INR JJ) t f) /\
        D DIV t <= d
        ==> abc_polar_line_retraction k II JJ A D (q * t)
              (\f. abc_polar_digit_splice k JJ t
                     (tr_sum_elim (\i:A. poly_0 k) (poly_var k))
                     (\g. L (abc_polar_dilate_pi k II A g))
                     (abc_polar_dilate_psi k II JJ A b f))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_polar_line_retraction; abc_polar_retraction] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun th ->
    ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP ABC_POLAR_DILATE_HOM_CLAUSES th))
   [ISPECL [`k:K ring`; `II:A->bool`; `JJ:B->bool`; `A:A->B->K`; `b:B->A->K`]
      ABC_POLAR_DILATE_PSI_HOM;
    ISPECL [`k:K ring`; `II:A->bool`; `JJ:B->bool`; `A:A->B->K`]
      ABC_POLAR_DILATE_PI_HOM] THEN
  SUBGOAL_THEN
   `abc_polar_poly_linear k (IMAGE INL II UNION IMAGE INR JJ) JJ
      (\g. (L:((A->num)->K)->((B->num)->K)) (abc_polar_dilate_pi k II A g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_DILATE_LINEAR_COMPOSE THEN
    EXISTS_TAC `II:A->bool` THEN ASM_SIMP_TAC[ETA_AX; ABC_POLAR_DILATE_HOM_LINEAR;
      ABC_POLAR_DILATE_PI_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A+B. x IN IMAGE INL II UNION IMAGE INR JJ
            ==> tr_sum_elim (\i:A. poly_0 k) (poly_var k) x IN
                ring_carrier(poly_ring (k:K ring) (JJ:B->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; tr_sum_elim; ABC_POLAR_POLY_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f a. f IN ring_carrier(poly_ring k (IMAGE INL II UNION IMAGE INR JJ)) /\
          abc_is_weighted_homogeneous k (\x:A+B. 1) f a
          ==> abc_is_weighted_homogeneous (k:K ring) (\i:A. 1)
                (abc_polar_dilate_pi k II (A:A->B->K) f) a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_POLAR_DILATE_PI_HOMOG THEN
    EXISTS_TAC `JJ:B->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABC_POLAR_DILATE_LINEAR_COMPOSE THEN
    EXISTS_TAC `IMAGE INL (II:A->bool) UNION IMAGE INR (JJ:B->bool)` THEN
    ASM_SIMP_TAC[ABC_POLAR_DIGIT_SPLICE_LINEAR_GEN; ETA_AX; ABC_POLAR_DILATE_HOM_LINEAR;
      ABC_POLAR_DILATE_PSI_CONST];
    ASM_SIMP_TAC[ABC_POLAR_DIGIT_SPLICE_ONE];
    MAP_EVERY X_GEN_TAC [`g:(A->num)->K`; `n:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC ABC_POLAR_DIGIT_SPLICE_HOMOG THEN
    MAP_EVERY EXISTS_TAC
     [`IMAGE INL (II:A->bool) UNION IMAGE INR (JJ:B->bool)`; `\x:A+B. 1`] THEN
    ASM_SIMP_TAC[ABC_POLAR_DILATE_PSI_HOMOG] THEN
    REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; tr_sum_elim;
                ABC_IS_WEIGHTED_HOMOGENEOUS_ZERO;
                BETA_RULE(ISPECL [`k:K ring`; `\j:B. 1`]
                  ABC_IS_WEIGHTED_HOMOGENEOUS_VAR)];
    MAP_EVERY X_GEN_TAC [`j:B`; `g:(A->num)->K`; `n:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABC_POLAR_DILATE_LIN_FORM_IN; ABC_POLAR_DILATE_PSI_FORM] THEN
    MATCH_MP_TAC ABC_POLAR_DIGIT_SPLICE_X_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`IMAGE INL (II:A->bool) UNION IMAGE INR (JJ:B->bool)`; `\x:A+B. 1`;
      `d:num`; `n:num`] THEN
    ASM_SIMP_TAC[tr_sum_elim; ABC_POLAR_DILATE_IN_VARS;
                 ABC_POLAR_DILATE_PSI_HOMOG] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[POLY_VAR; ABC_POLAR_DILATE_IN_VARS; ABC_POLAR_DILATE_PI_VAR];
      TRANS_TAC LE_TRANS `D DIV t` THEN
      ASM_SIMP_TAC[DIV_MONO]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_POW; POLY_VAR; GSYM RING_POW_POW] THEN
    MATCH_MP_TAC ABC_POLAR_DIGIT_SPLICE_KILL THEN
    ASM_SIMP_TAC[RING_POW; POLY_VAR; ABC_POLAR_DILATE_PI_PSI_VAR]]);;

let ABC_POLAR_LINE_RETRACTION_DILATE = prove
 (`!(II:A->bool) (JJ:B->bool) p (A:A->B->int) (b:B->A->int) d q L e D.
        FINITE II /\ FINITE JJ /\ prime p /\
        (!i j. i IN II /\ j IN JJ
               ==> A i j IN ring_carrier(integer_mod_ring p) /\
                   b j i IN ring_carrier(integer_mod_ring p)) /\
        abc_polar_line_retraction (integer_mod_ring p) II JJ A d q L /\
        (!j l. j IN JJ /\ l IN JJ
               ==> ring_sum (integer_mod_ring p) II
                     (\i. ring_mul (integer_mod_ring p) (b j i) (A i l)) =
                   (if j = l then ring_1 (integer_mod_ring p)
                    else ring_0 (integer_mod_ring p))) /\
        D DIV (p EXP e) <= d
        ==> ?L'. abc_polar_line_retraction (integer_mod_ring p) II JJ A D
                   (q * p EXP e) L'`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\f. abc_polar_digit_splice (integer_mod_ring p) JJ (p EXP e)
          (tr_sum_elim (\i:A. poly_0 (integer_mod_ring p))
                       (poly_var (integer_mod_ring p)))
          (\g. (L:((A->num)->int)->((B->num)->int))
                 (abc_polar_dilate_pi (integer_mod_ring p) II A g))
          (abc_polar_dilate_psi (integer_mod_ring p) II JJ A b f)` THEN
  ASM_SIMP_TAC[ABC_POLAR_DILATE_GEN; ABC_POLAR_DILATE_FROBENIUS; EXP_EQ_0; LT_NZ;
    PRIME_IMP_NZ]);;
