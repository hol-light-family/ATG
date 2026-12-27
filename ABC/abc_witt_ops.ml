(* ========================================================================= *)
(* Witt degree and the ring operations: abc_witt_w_deg p s r w d x (slot j   *)
(* of the Witt vector x of polynomials has weighted degree at most d p^j) is *)
(* preserved by addition and negation, and the bounds add under              *)
(* multiplication; likewise the lower bounds abc_witt_w_low and homogeneity  *)
(* abc_witt_w_homog (signed weights and bounds allowed). Zero, one, sums,    *)
(* products, powers, constants, Teichmuller lifts and weight arithmetic.     *)
(* These are the homogeneities of the Witt ring laws used in paragraph 2 of  *)
(* the paper.                                                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Encodings of ABC/abc_witt_defs.ml and ABC/abc_witt_basic.ml. A Witt     *)
(*   vector of polynomials is an element of                                  *)
(*   abc_witt_w p s (poly_ring r (:V)); the ring statements assume           *)
(*   prime p /\ ~(p = 2).                                                    *)
(* - Proofs: the integer Witt polynomials are shown homogeneous              *)
(*   (ABC_WITT_ADD_POLY_HOMOG and ABC_WITT_MUL_POLY_HOMOG, the variable of   *)
(*   index i having weight p^i) from the ghost identities WITT_ADD_POLY_SUM  *)
(*   and WITT_MUL_POLY_SUM by strong induction, and the slot bounds for      *)
(*   abc_witt_w_deg follow by substitution; those for abc_witt_w_low and     *)
(*   abc_witt_w_homog follow from them (ABC_WITT_WLOW_IFF_WDEG_NEG,          *)
(*   ABC_WITT_W_HOMOG_OF).                                                   *)
(* - The multiple c . w of a weight is (\i. c times w i), the negative -w    *)
(*   is (\i. --(w i)); finite sums and products of Witt vectors are          *)
(*   ring_sum and ring_product of the Witt ring over a finite index set.     *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 51 of the 74 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_witt_basic.ml";;
needs "ABC/abc_witt_eval.ml";;
needs "ABC/abc_witt_weights_subst.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Homogeneity of the Witt addition and multiplication polynomials.          *)
(* ------------------------------------------------------------------------- *)

let ABC_WITT_GHOST_EXP = prove
 (`!p c i k. (i:num) <= k
             ==> &(p EXP (k - i)) * (c * &p pow i) = c * &p pow k`,
  ASM_SMT_TAC[REAL_POW_ADD; REAL_OF_NUM_POW]);;

let ABC_WITT_HOMOG_INT_CANCEL = prove
 (`!(u:V->real) d n (f:(V->num)->int).
        ~(n = 0) /\ ring_polynomial integer_ring f /\
        abc_witt_homog integer_ring u d
          (poly_mul integer_ring (poly_const integer_ring (&n)) f)
        ==> abc_witt_homog integer_ring u d f`,
  ASM_SMT_TAC[POLY_MUL_CONST; INTEGER_RING; abc_witt_homog; abc_witt_on_supp; INT_ENTIRE]);;

let ABC_WITT_HOMOG_RING_ADD = prove
 (`!(r:A ring) (s:V->bool) (w:V->real) d f g.
        abc_witt_homog r w d f /\ abc_witt_homog r w d g
        ==> abc_witt_homog r w d (ring_add (poly_ring r s) f g)`,
  ASM_SMT_TAC[POLY_RING_CLAUSES; ABC_WITT_HOMOG_ADD]);;

let ABC_WITT_HOMOG_RING_SUB = prove
 (`!(r:A ring) (s:V->bool) (w:V->real) d f g.
        abc_witt_homog r w d f /\ abc_witt_homog r w d g
        ==> abc_witt_homog r w d (ring_sub (poly_ring r s) f g)`,
  ASM_SMT_TAC[POLY_RING_CLAUSES; ABC_WITT_HOMOG_SUB]);;

let ABC_WITT_HOMOG_RING_MUL = prove
 (`!(r:A ring) (s:V->bool) (w:V->real) d e f g.
        f IN ring_carrier(poly_ring r s) /\ g IN ring_carrier(poly_ring r s) /\
        abc_witt_homog r w d f /\ abc_witt_homog r w e g
        ==> abc_witt_homog r w (d + e) (ring_mul (poly_ring r s) f g)`,
  ASM_SMT_TAC[POLY_RING_CLAUSES; ABC_WITT_HOMOG_MUL; POLY_RING_IMP_POLYNOMIAL]);;

let ABC_WITT_GHOST_SUM_HOMOG = prove
 (`!p (u:V->real) c (S:num->(V->num)->int) k t.
        t SUBSET {i | i <= k} /\
        (!i. S i IN ring_carrier(poly_ring integer_ring (:V))) /\
        (!i. i IN t ==> abc_witt_homog integer_ring u (c * &p pow i) (S i))
        ==> abc_witt_homog integer_ring u (c * &p pow k)
              (ring_sum (poly_ring integer_ring (:V)) t
                 (\i. ring_mul (poly_ring integer_ring (:V))
                        (ring_of_num (poly_ring integer_ring (:V)) (p EXP i))
                        (ring_pow (poly_ring integer_ring (:V)) (S i)
                                  (p EXP (k - i)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_WITT_HOMOG_SUM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_NUMSEG_LE];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL; RING_OF_NUM; RING_POW; POLY_RING_CLAUSES; RING_OF_NUM_POLY_RING;
    ABC_WITT_HOMOG_C_MUL; POLY_RING_IMP_POLYNOMIAL; ABC_WITT_GHOST_EXP;
    ABC_WITT_HOMOG_POW]);;

let ABC_WITT_GHOST_HOMOG = prove
 (`!p (u:V->real) c (S:num->(V->num)->int).
        ~(p = 0) /\
        (!i. S i IN ring_carrier(poly_ring integer_ring (:V))) /\
        (!k. abc_witt_homog integer_ring u (c * &p pow k)
               (ring_sum (poly_ring integer_ring (:V)) {i | i <= k}
                 (\i. ring_mul (poly_ring integer_ring (:V))
                        (ring_of_num (poly_ring integer_ring (:V)) (p EXP i))
                        (ring_pow (poly_ring integer_ring (:V)) (S i)
                                  (p EXP (k - i))))))
        ==> !k. abc_witt_homog integer_ring u (c * &p pow k) (S k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "G"))) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_polynomial integer_ring ((S:num->(V->num)->int) k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL]; ALL_TAC] THEN
  USE_THEN "G" (MP_TAC o SPEC `k:num`) THEN
  SUBGOAL_THEN `{i:num | i <= k} = k INSERT {i | i < k}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
               RING_MUL; RING_OF_NUM; SUB_REFL; EXP; RING_POW_1] THEN
  ABBREV_TAC
   `R = ring_sum (poly_ring integer_ring (:V)) {i | i < k}
          (\i. ring_mul (poly_ring integer_ring (:V))
                 (ring_of_num (poly_ring integer_ring (:V)) (p EXP i))
                 (ring_pow (poly_ring integer_ring (:V))
                    ((S:num->(V->num)->int) i) (p EXP (k - i))))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `abc_witt_homog integer_ring (u:V->real) (c * &p pow k) R`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[ABC_WITT_GHOST_SUM_HOMOG; SUBSET; IN_ELIM_THM; LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `R IN ring_carrier(poly_ring integer_ring (:V))` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  MATCH_MP_TAC ABC_WITT_HOMOG_INT_CANCEL THEN EXISTS_TAC `p EXP k` THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN
  SUBGOAL_THEN
   `poly_mul integer_ring (poly_const integer_ring (&(p EXP k)))
             ((S:num->(V->num)->int) k) =
    ring_sub (poly_ring integer_ring (:V))
      (ring_add (poly_ring integer_ring (:V))
        (ring_mul (poly_ring integer_ring (:V))
          (ring_of_num (poly_ring integer_ring (:V)) (p EXP k)) (S k)) R) R`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN TRANS_TAC EQ_TRANS `ring_mul (poly_ring integer_ring (:V)) (ring_of_num
      (poly_ring integer_ring (:V)) (p EXP k)) ((S:num->(V->num)->int) k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE `ring_sub r (ring_add r x y) y = x:A`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
      REWRITE_TAC[POLY_RING_CLAUSES; RING_OF_NUM_POLY_RING;
                  INTEGER_RING_OF_NUM]];
    MATCH_MP_TAC ABC_WITT_HOMOG_RING_SUB THEN ASM_REWRITE_TAC[]]);;

let ABC_WITT_GHOST_VAR_HOMOG = prove
 (`!p (u:V->real) c (x:num->V) k.
        (!i. u (x i) = c * &p pow i)
        ==> abc_witt_homog integer_ring u (c * &p pow k)
              (ring_sum (poly_ring integer_ring (:V)) {i | i <= k}
                 (\i. ring_mul (poly_ring integer_ring (:V))
                        (ring_of_num (poly_ring integer_ring (:V)) (p EXP i))
                        (ring_pow (poly_ring integer_ring (:V))
                           (poly_var integer_ring (x i)) (p EXP (k - i)))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABC_WITT_GHOST_SUM_HOMOG THEN ASM_SMT_TAC[POLY_VAR_UNIV;
    ABC_WITT_HOMOG_X]);;

let ABC_WITT_ADD_POLY_HOMOG_BASE = prove
 (`!p. prime p
       ==> !k. abc_witt_homog integer_ring (\v:bool#num. &p pow SND v)
                              (&p pow k) (witt_add_poly p k)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WITT_ADD_POLY_SUM) THEN
  MP_TAC(ISPECL [`p:num`; `\v:bool#num. &p pow SND v`; `&1`;
                 `witt_add_poly p`] ABC_WITT_GHOST_HOMOG) THEN
  ASM_SIMP_TAC[REAL_MUL_LID; PRIME_IMP_NZ] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `k:num` THEN MATCH_MP_TAC ABC_WITT_HOMOG_RING_ADD THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `\v:bool#num. &p pow SND v`; `&1`;
                   `\i:num. (T,i)`; `k:num`] ABC_WITT_GHOST_VAR_HOMOG);
    MP_TAC(ISPECL [`p:num`; `\v:bool#num. &p pow SND v`; `&1`;
                   `\i:num. (F,i)`; `k:num`] ABC_WITT_GHOST_VAR_HOMOG)] THEN
  REWRITE_TAC[REAL_MUL_LID]);;

let ABC_WITT_MUL_POLY_HOMOG_T = prove
 (`!p. prime p
       ==> !k. abc_witt_homog integer_ring
                 (\v:bool#num. if FST v then &p pow SND v else &0)
                 (&p pow k) (witt_mul_poly p k)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WITT_MUL_POLY_SUM) THEN
  MP_TAC(ISPECL [`p:num`; `\v:bool#num. if FST v then &p pow SND v else &0`;
                 `&1`; `witt_mul_poly p`] ABC_WITT_GHOST_HOMOG) THEN
  ASM_SIMP_TAC[REAL_MUL_LID; PRIME_IMP_NZ] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `k:num` THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_ADD_RID] THEN
  MATCH_MP_TAC ABC_WITT_HOMOG_RING_MUL THEN REWRITE_TAC[RING_SUM] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `\v:bool#num. if FST v then &p pow SND v else &0`;
                   `&1`; `\i:num. (T,i)`; `k:num`] ABC_WITT_GHOST_VAR_HOMOG) THEN
    REWRITE_TAC[REAL_MUL_LID];
    MP_TAC(ISPECL [`p:num`; `\v:bool#num. if FST v then &p pow SND v else &0`;
                   `&0`; `\i:num. (F,i)`; `k:num`] ABC_WITT_GHOST_VAR_HOMOG) THEN
    REWRITE_TAC[REAL_MUL_LZERO]]);;

let ABC_WITT_MUL_POLY_HOMOG_F = prove
 (`!p. prime p
       ==> !k. abc_witt_homog integer_ring
                 (\v:bool#num. if FST v then &0 else &p pow SND v)
                 (&p pow k) (witt_mul_poly p k)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WITT_MUL_POLY_SUM) THEN
  MP_TAC(ISPECL [`p:num`; `\v:bool#num. if FST v then &0 else &p pow SND v`;
                 `&1`; `witt_mul_poly p`] ABC_WITT_GHOST_HOMOG) THEN
  ASM_SIMP_TAC[REAL_MUL_LID; PRIME_IMP_NZ] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `k:num` THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_ADD_LID] THEN
  MATCH_MP_TAC ABC_WITT_HOMOG_RING_MUL THEN REWRITE_TAC[RING_SUM] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `\v:bool#num. if FST v then &0 else &p pow SND v`;
                   `&0`; `\i:num. (T,i)`; `k:num`] ABC_WITT_GHOST_VAR_HOMOG) THEN
    REWRITE_TAC[REAL_MUL_LZERO];
    MP_TAC(ISPECL [`p:num`; `\v:bool#num. if FST v then &0 else &p pow SND v`;
                   `&1`; `\i:num. (F,i)`; `k:num`] ABC_WITT_GHOST_VAR_HOMOG) THEN
    REWRITE_TAC[REAL_MUL_LID]]);;

let ABC_WITT_ADD_POLY_POLYNOMIAL = prove
 (`!p k. prime p ==> ring_polynomial integer_ring (witt_add_poly p k)`,
  ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; WITT_ADD_POLY_SUM]);;

let ABC_WITT_MUL_POLY_POLYNOMIAL = prove
 (`!p k. prime p ==> ring_polynomial integer_ring (witt_mul_poly p k)`,
  ASM_SMT_TAC[POLY_RING_IMP_POLYNOMIAL; WITT_MUL_POLY_SUM]);;

let ABC_WITT_ADD_POLY_HOMOG = prove
 (`!p d k. prime p
           ==> abc_witt_homog integer_ring (\v:bool#num. d * &p pow SND v)
                 (d * &p pow k) (witt_add_poly p k)`,
  ASM_SMT_TAC[ABC_WITT_HOMOG_SCALED; ABC_WITT_ADD_POLY_HOMOG_BASE]);;

let ABC_WITT_MUL_POLY_HOMOG = prove
 (`!p d e k. prime p
           ==> abc_witt_homog integer_ring
                 (\v:bool#num. if FST v then d * &p pow SND v
                               else e * &p pow SND v)
                 ((d + e) * &p pow k) (witt_mul_poly p k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\v:bool#num. if FST v then d * &p pow SND v else e * &p pow SND v) =
    (\v. (\v. d * (if FST v then &p pow SND v else &0)) v +
         (\v. e * (if FST v then &0 else &p pow SND v)) v)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ADD_RDISTRIB; ABC_WITT_HOMOG_ADD_WEIGHT; ABC_WITT_MUL_POLY_POLYNOMIAL;
    ABC_WITT_HOMOG_SCALED; ABC_WITT_MUL_POLY_HOMOG_T; ABC_WITT_MUL_POLY_HOMOG_F]);;

let ABC_WITT_ADD_POLY_DEG = prove
 (`!p d k. prime p
           ==> abc_witt_deg integer_ring (\v:bool#num. d * &p pow SND v)
                 (d * &p pow k) (witt_add_poly p k)`,
  MESON_TAC[ABC_WITT_ADD_POLY_HOMOG; ABC_WITT_HOMOG_DEG]);;

let ABC_WITT_MUL_POLY_DEG = prove
 (`!p d e k. prime p
           ==> abc_witt_deg integer_ring
                 (\v:bool#num. if FST v then d * &p pow SND v
                               else e * &p pow SND v)
                 ((d + e) * &p pow k) (witt_mul_poly p k)`,
  MESON_TAC[ABC_WITT_MUL_POLY_HOMOG; ABC_WITT_HOMOG_DEG]);;

let ABC_WITT_SLOT_DEG = prove
 (`!(r:A ring) (w:V->real) (u:bool#num->real) D P (x:num->(V->num)->A) y.
        ring_polynomial integer_ring P /\
        abc_witt_deg integer_ring u D P /\
        (!j. x j IN ring_carrier(poly_ring r (:V))) /\
        (!j. y j IN ring_carrier(poly_ring r (:V))) /\
        (!j. abc_witt_deg r w (u (T,j)) (x j)) /\
        (!j. abc_witt_deg r w (u (F,j)) (y j))
        ==> abc_witt_deg r w D
              (poly_extend (integer_ring,poly_ring r (:V))
                 (ring_of_int (poly_ring r (:V)))
                 (\v. if FST v then x (SND v) else y (SND v)) P)`,
  ASM_SMT_TAC[ABC_WITT_DEG_EVAL2_HOM; RING_HOMOMORPHISM_INTEGER_RING_OF_INT; RING_OF_INT_POLY_RING;
    ABC_WITT_DEG_C]);;

let ABC_WITT_W_DEG_ALL = prove
 (`!p s (r:A ring) (w:V->real) d x.
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_w_deg p s r w d x
        ==> !j. abc_witt_deg r w (d * &p pow j) (x j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `(j:num) < s` THENL
   [ASM_SMT_TAC[abc_witt_w_deg];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABC_WITT_W_CARRIER; POLY_RING_CLAUSES; ABC_WITT_DEG_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Degree, lower bound and homogeneity under the ring operations.            *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_W_DEG_ADD = prove
 (`!p s (r:A ring) (w:V->real) d x y.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_w_deg p s r w d x /\ abc_witt_w_deg p s r w d y
        ==> abc_witt_w_deg p s r w d (ring_add (abc_witt_w p s (poly_ring r (:V))) x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_WITT_W_DEG_ALL) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `w:V->real`; `d:real`;
                 `y:num->(V->num)->A`] ABC_WITT_W_DEG_ALL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[abc_witt_w_deg; ABC_WITT_W] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_WITT_SLOT_DEG THEN
  EXISTS_TAC `\v:bool#num. d * &p pow SND v` THEN
  ASM_SMT_TAC[ABC_WITT_ADD_POLY_POLYNOMIAL; ABC_WITT_ADD_POLY_DEG; ABC_WITT_W_SLOT_IN_CARRIER]);;
let ABC_WITT_W_DEG_NEG = prove
 (`!p s (r:A ring) (w:V->real) d x.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ abc_witt_w_deg p s r w d x
        ==> abc_witt_w_deg p s r w d (ring_neg (abc_witt_w p s (poly_ring r (:V))) x)`,
  ASM_SMT_TAC[abc_witt_w_deg; ABC_WITT_W; POLY_RING_CLAUSES; ABC_WITT_DEG_NEG]);;
let ABC_WITT_W_DEG_MUL = prove
 (`!p s (r:A ring) (w:V->real) d e x y.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_w_deg p s r w d x /\ abc_witt_w_deg p s r w e y
        ==> abc_witt_w_deg p s r w (d + e) (ring_mul (abc_witt_w p s (poly_ring r (:V))) x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_WITT_W_DEG_ALL) THEN
  MP_TAC(ISPECL [`p:num`; `s:num`; `r:A ring`; `w:V->real`; `e:real`;
                 `y:num->(V->num)->A`] ABC_WITT_W_DEG_ALL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[abc_witt_w_deg; ABC_WITT_W] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_WITT_SLOT_DEG THEN
  ASM_SMT_TAC[ABC_WITT_MUL_POLY_POLYNOMIAL; ABC_WITT_MUL_POLY_DEG; ABC_WITT_W_SLOT_IN_CARRIER]);;
(* A lower bound is a degree bound for the negated weight; homogeneous is    *)
(* degree bound and lower bound: the lemmas below for abc_witt_w_low and     *)
(* abc_witt_w_homog follow from those for abc_witt_w_deg.                    *)
let ABC_WITT_WLOW_IFF_WDEG_NEG = prove
 (`!p s (r:A ring) (w:V->real) d (x:num->(V->num)->A).
        abc_witt_w_low p s r w d x <=> abc_witt_w_deg p s r (\i. --(w i)) (--d) x`,
  ASM_SIMP_TAC[abc_witt_w_low; abc_witt_w_deg; abc_witt_low; abc_witt_deg; abc_witt_weight;
    REAL_MUL_RNEG; SUM_NEG; REAL_MUL_LNEG; REAL_LE_NEG2]);;
let ABC_WITT_W_HOMOG_DEG = prove
 (`!p s (r:A ring) (w:V->real) d (x:num->(V->num)->A).
        abc_witt_w_homog p s r w d x ==> abc_witt_w_deg p s r w d x`,
  ASM_SIMP_TAC[abc_witt_w_homog; abc_witt_w_deg; ABC_WITT_HOMOG_DEG]);;
let ABC_WITT_W_HOMOG_LOW = prove
 (`!p s (r:A ring) (w:V->real) d (x:num->(V->num)->A).
        abc_witt_w_homog p s r w d x ==> abc_witt_w_low p s r w d x`,
  REWRITE_TAC[abc_witt_w_homog; abc_witt_w_low] THEN
  MESON_TAC[ABC_WITT_HOMOG_LOW]);;
let ABC_WITT_W_HOMOG_OF = prove
 (`!p s (r:A ring) (w:V->real) d (x:num->(V->num)->A).
        abc_witt_w_deg p s r w d x /\ abc_witt_w_low p s r w d x
        ==> abc_witt_w_homog p s r w d x`,
  REWRITE_TAC[abc_witt_w_homog; abc_witt_w_deg; abc_witt_w_low] THEN
  MESON_TAC[ABC_WITT_HOMOG_OF]);;

let ABC_WITT_W_LOW_ADD = prove
 (`!p s (r:A ring) (w:V->real) d x y.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_w_low p s r w d x /\ abc_witt_w_low p s r w d y
        ==> abc_witt_w_low p s r w d (ring_add (abc_witt_w p s (poly_ring r (:V))) x y)`,
  REWRITE_TAC[ABC_WITT_WLOW_IFF_WDEG_NEG; ABC_WITT_W_DEG_ADD]);;

let ABC_WITT_W_LOW_MUL = prove
 (`!p s (r:A ring) (w:V->real) d e x y.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_w_low p s r w d x /\ abc_witt_w_low p s r w e y
        ==> abc_witt_w_low p s r w (d + e) (ring_mul (abc_witt_w p s (poly_ring r (:V))) x y)`,
  REWRITE_TAC[ABC_WITT_WLOW_IFF_WDEG_NEG; REAL_NEG_ADD; ABC_WITT_W_DEG_MUL]);;

let ABC_WITT_W_HOMOG_ADD = prove
 (`!p s (r:A ring) (w:V->real) d x y.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_w_homog p s r w d x /\ abc_witt_w_homog p s r w d y
        ==> abc_witt_w_homog p s r w d (ring_add (abc_witt_w p s (poly_ring r (:V))) x y)`,
  SMT_TAC[ABC_WITT_W_HOMOG_OF; ABC_WITT_W_HOMOG_DEG; ABC_WITT_W_HOMOG_LOW; ABC_WITT_W_DEG_ADD;
          ABC_WITT_W_LOW_ADD]);;

let ABC_WITT_W_HOMOG_MUL = prove
 (`!p s (r:A ring) (w:V->real) d e x y.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_w_homog p s r w d x /\ abc_witt_w_homog p s r w e y
        ==> abc_witt_w_homog p s r w (d + e) (ring_mul (abc_witt_w p s (poly_ring r (:V))) x y)`,
  SMT_TAC[ABC_WITT_W_HOMOG_OF; ABC_WITT_W_HOMOG_DEG; ABC_WITT_W_HOMOG_LOW; ABC_WITT_W_DEG_MUL;
          ABC_WITT_W_LOW_MUL]);;
let ABC_WITT_W_DEG_MONO = prove
 (`!p s (r:A ring) (w:V->real) d e (x:num->(V->num)->A).
        abc_witt_w_deg p s r w d x /\ d <= e ==> abc_witt_w_deg p s r w e x`,
  ASM_SMT_TAC[abc_witt_w_deg; ABC_WITT_DEG_MONO; REAL_LE_RMUL; REAL_POW_LE]);;
let ABC_WITT_W_LOW_MONO = prove
 (`!p s (r:A ring) (w:V->real) d e (x:num->(V->num)->A).
        abc_witt_w_low p s r w d x /\ e <= d ==> abc_witt_w_low p s r w e x`,
  ASM_SMT_TAC[abc_witt_w_low; ABC_WITT_LOW_MONO; REAL_LE_RMUL; REAL_POW_LE]);;
let ABC_WITT_W_LOW_ANY = prove
 (`!p s (r:A ring) (w:V->real) (x:num->(V->num)->A).
        (!i. &0 <= w i) ==> abc_witt_w_low p s r w (&0) x`,
  SIMP_TAC[abc_witt_w_low; REAL_MUL_LZERO; ABC_WITT_LOW_ANY]);;

(* ------------------------------------------------------------------------- *)
(* More operation bounds.                                                    *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_W_DEG_ZERO = prove
 (`!p s (r:A ring) (w:V->real) d.
        prime p /\ ~(p = 2) ==> abc_witt_w_deg p s r w d (ring_0(abc_witt_w p s (poly_ring r (:V))))`,
  SIMP_TAC[abc_witt_w_deg; ABC_WITT_W; POLY_RING_CLAUSES; ABC_WITT_DEG_ZERO]);;
let ABC_WITT_W_DEG_SUB = prove
 (`!p s (r:A ring) (w:V->real) d x y.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ y IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
        abc_witt_w_deg p s r w d x /\ abc_witt_w_deg p s r w d y
        ==> abc_witt_w_deg p s r w d (ring_sub (abc_witt_w p s (poly_ring r (:V))) x y)`,
  ASM_SMT_TAC[ring_sub; ABC_WITT_W_DEG_ADD; RING_NEG; ABC_WITT_W_DEG_NEG]);;
let ABC_WITT_W_DEG_SUM = prove
 (`!p s (r:A ring) (w:V->real) d (t:K->bool) z.
        prime p /\ ~(p = 2) /\ FINITE t /\
        (!i. i IN t ==> z i IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ abc_witt_w_deg p s r w d (z i))
        ==> abc_witt_w_deg p s r w d (ring_sum (abc_witt_w p s (poly_ring r (:V))) t z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_CLOSED THEN
  ASM_SIMP_TAC[ABC_WITT_W_DEG_ZERO; ABC_WITT_W_DEG_ADD]);;
let ABC_WITT_W_DEG_MAP_C = prove
 (`!p s (r:A ring) (w:V->real) (x:num->A).
        abc_witt_w_deg p s r w (&0) ((poly_const r:A->(V->num)->A) o x)`,
  ASM_SMT_TAC[abc_witt_w_deg; o_THM; ABC_WITT_DEG_C]);;
let ABC_WITT_W_DEG_ONE = prove
 (`!p s (r:A ring) (w:V->real).
        prime p /\ ~(p = 2) ==> abc_witt_w_deg p s r w (&0) (ring_1(abc_witt_w p s (poly_ring r (:V))))`,
  ASM_SMT_TAC[abc_witt_w_deg; ABC_WITT_W; POLY_RING_CLAUSES; ABC_WITT_DEG_ZERO;
    ABC_WITT_DEG_ONE]);;
let ABC_WITT_W_DEG_PROD = prove
 (`!p s (r:A ring) (w:V->real) (t:K->bool) z c.
        prime p /\ ~(p = 2) /\ FINITE t /\
        (!i. i IN t ==> z i IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ abc_witt_w_deg p s r w (c i) (z i))
        ==> abc_witt_w_deg p s r w (sum t c) (ring_product (abc_witt_w p s (poly_ring r (:V))) t z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!i. i IN t
                   ==> (z:K->num->(V->num)->A) i IN
                       ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\
                       abc_witt_w_deg p s r (w:V->real) (c i) (z i)` THEN
  UNDISCH_TAC `FINITE (t:K->bool)` THEN
  SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; SUM_CLAUSES; ABC_WITT_W_DEG_ONE; FORALL_IN_INSERT;
    ABC_WITT_W_DEG_MUL; RING_PRODUCT]);;
let ABC_WITT_W_DEG_POW = prove
 (`!p s (r:A ring) (w:V->real) d x n.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ abc_witt_w_deg p s r w d x
        ==> abc_witt_w_deg p s r w (&n * d) (ring_pow (abc_witt_w p s (poly_ring r (:V))) x n)`,
  REPLICATE_TAC 6 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; REAL_MUL_LZERO; ABC_WITT_W_DEG_ONE];
    ASM_SMT_TAC[ring_pow; REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB; ABC_WITT_W_DEG_MUL; RING_POW]]);;
let ABC_WITT_W_LOW_ZERO = prove
 (`!p s (r:A ring) (w:V->real) d.
        prime p /\ ~(p = 2) ==> abc_witt_w_low p s r w d (ring_0(abc_witt_w p s (poly_ring r (:V))))`,
  SIMP_TAC[abc_witt_w_low; ABC_WITT_W; POLY_RING_CLAUSES; ABC_WITT_LOW_ZERO]);;

let ABC_WITT_W_LOW_SUM = prove
 (`!p s (r:A ring) (w:V->real) d (t:K->bool) z.
        prime p /\ ~(p = 2) /\ FINITE t /\
        (!i. i IN t ==> z i IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ abc_witt_w_low p s r w d (z i))
        ==> abc_witt_w_low p s r w d (ring_sum (abc_witt_w p s (poly_ring r (:V))) t z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_CLOSED THEN
  ASM_SIMP_TAC[ABC_WITT_W_LOW_ZERO; ABC_WITT_W_LOW_ADD]);;
let ABC_WITT_W_LOW_MAP_C = prove
 (`!p s (r:A ring) (w:V->real) (x:num->A).
        abc_witt_w_low p s r w (&0) ((poly_const r:A->(V->num)->A) o x)`,
  REWRITE_TAC[ABC_WITT_WLOW_IFF_WDEG_NEG; REAL_NEG_0; ABC_WITT_W_DEG_MAP_C]);;

let ABC_WITT_W_LOW_POW = prove
 (`!p s (r:A ring) (w:V->real) d x n.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ abc_witt_w_low p s r w d x
        ==> abc_witt_w_low p s r w (&n * d) (ring_pow (abc_witt_w p s (poly_ring r (:V))) x n)`,
  REWRITE_TAC[ABC_WITT_WLOW_IFF_WDEG_NEG; GSYM REAL_MUL_RNEG; ABC_WITT_W_DEG_POW]);;
let ABC_WITT_W_HOMOG_ZERO = prove
 (`!p s (r:A ring) (w:V->real) d.
        prime p /\ ~(p = 2) ==> abc_witt_w_homog p s r w d (ring_0(abc_witt_w p s (poly_ring r (:V))))`,
  SIMP_TAC[abc_witt_w_homog; ABC_WITT_W; POLY_RING_CLAUSES; ABC_WITT_HOMOG_ZERO]);;

let ABC_WITT_W_HOMOG_SUM = prove
 (`!p s (r:A ring) (w:V->real) d (t:K->bool) z.
        prime p /\ ~(p = 2) /\ FINITE t /\
        (!i. i IN t ==> z i IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ abc_witt_w_homog p s r w d (z i))
        ==> abc_witt_w_homog p s r w d (ring_sum (abc_witt_w p s (poly_ring r (:V))) t z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_CLOSED THEN
  ASM_SIMP_TAC[ABC_WITT_W_HOMOG_ZERO; ABC_WITT_W_HOMOG_ADD]);;
let ABC_WITT_W_HOMOG_MAP_C = prove
 (`!p s (r:A ring) (w:V->real) (x:num->A).
        abc_witt_w_homog p s r w (&0) ((poly_const r:A->(V->num)->A) o x)`,
  ASM_SMT_TAC[abc_witt_w_homog; o_THM; ABC_WITT_HOMOG_C]);;

let ABC_WITT_W_HOMOG_POW = prove
 (`!p s (r:A ring) (w:V->real) d x n.
        prime p /\ ~(p = 2) /\ x IN ring_carrier(abc_witt_w p s (poly_ring r (:V))) /\ abc_witt_w_homog p s r w d x
        ==> abc_witt_w_homog p s r w (&n * d) (ring_pow (abc_witt_w p s (poly_ring r (:V))) x n)`,
  ASM_SIMP_TAC[ABC_WITT_W_HOMOG_OF; ABC_WITT_W_DEG_POW; ABC_WITT_W_LOW_POW; ABC_WITT_W_HOMOG_DEG;
    ABC_WITT_W_HOMOG_LOW]);;

(* ------------------------------------------------------------------------- *)
(* Teichmuller lifts, the base slot, weight arithmetic.                      *)
(* ------------------------------------------------------------------------- *)
let ABC_WITT_W_DEG_TEICH = prove
 (`!p s (r:A ring) (w:V->real) d f.
        abc_witt_deg r w d f ==> abc_witt_w_deg p s r w d (abc_witt_w_teich (poly_ring r (:V)) s f)`,
  ASM_SMT_TAC[abc_witt_w_deg; abc_witt_w_teich; real_pow; POLY_RING_CLAUSES;
    ABC_WITT_DEG_ZERO]);;

let ABC_WITT_W_LOW_TEICH = prove
 (`!p s (r:A ring) (w:V->real) d f.
        abc_witt_low r w d f ==> abc_witt_w_low p s r w d (abc_witt_w_teich (poly_ring r (:V)) s f)`,
  ASM_SMT_TAC[abc_witt_w_low; abc_witt_w_teich; real_pow; POLY_RING_CLAUSES;
    ABC_WITT_LOW_ZERO]);;

let ABC_WITT_W_LOW_SCALED = prove
 (`!p s (r:A ring) (w:V->real) d (x:num->(V->num)->A) c.
        abc_witt_w_low p s r w d x /\ &0 <= c ==> abc_witt_w_low p s r (\i. c * w i) (c * d) x`,
  ASM_SMT_TAC[abc_witt_w_low; ABC_WITT_LOW_SCALED]);;
