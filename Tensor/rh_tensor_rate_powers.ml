(* ========================================================================= *)
(* Unbounded precision receipts. Scalar multiples are restrictions           *)
(* (RH_TENSOR_RATE_RES_SCALAR); a dual annihilation statement gives a linear *)
(* span (RH_TENSOR_RATE_POWER_COMPARISON_SPAN); away from number fields a    *)
(* dual ticket of a base change by restrictions of y gives x below m times y *)
(* in the tensor classes (RH_TENSOR_RATE_POWER_COMPARISON_TICKET),           *)
(* asymptotic orders of base changes give power comparisons with             *)
(* subexponential multiplicity (RH_TENSOR_RATE_POWER_COMPARISON_POWERS), and *)
(* spectral points respect them (RH_TENSOR_RATE_POWER_COMPARISON_EPS,        *)
(* _COMPARE).                                                                *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_rank.ml,                                  *)
(* Tensor/tr_schanuel_tensor_price_mask.ml).                                 *)
(* - The multiple of t by the scalar c is \x. ring_mul k c (t x).            *)
(* - RH_TENSOR_RATE_POWER_COMPARISON_SPAN: X and Is are finite sets of any   *)
(*   types; f ranges over the functions with values in the carrier on X; the *)
(*   linear combination of the w i is the pointwise ring_sum over Is.        *)
(* - The sites are a finite nonempty set s; the ring homomorphism is sg with *)
(*   ring_homomorphism (k,l) sg (fields k, l); Bs is a set of objects; the   *)
(*   base changes of the restrictions of y are the image under               *)
(*   tr_schanuel_tensor_price_obj_base l sg of the objects z of s with       *)
(*   tr_schanuel_tensor_price_obj_res k y z; the dual bound and the          *)
(*   asymptotic order are tr_schanuel_tensor_price_dual_bound and            *)
(*   tr_schanuel_tensor_price_asymptotic_order of                            *)
(*   Tensor/tr_schanuel_tensor_price_basic.ml; the class of a natural number *)
(*   and the powers of classes are rh_tensor_rate_tensor_class_nat and       *)
(*   rh_tensor_rate_tensor_class_pow; for all large n is written             *)
(*   ?N. !n. N <= n ==> ...; 2 ^ b is &2 rpow b.                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 15 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_rank.ml";;
needs "Tensor/tr_schanuel_tensor_price_mask.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TENSOR_RATE_RES_SCALAR = prove
 (`!(k:A ring) (L:(S)layout) t c.
        field k /\ (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        c IN ring_carrier k
        ==> tr_schanuel_tensor_price_obj_res k (tr_schanuel_tensor_price_raw_obj k (L,t))
              (tr_schanuel_tensor_price_raw_obj k (L,\x. ring_mul k c (t x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(L:(S)layout,t:idx->A)`;
                 `(L:(S)layout,(\x. ring_mul k c ((t:idx->A) x)))`]
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_tensor_price_raw; RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_CONGR; TR_TENSOR_LAYOUT_RES_MUL; TR_TENSOR_LAYOUT_PURE_CONST;
    RING_MUL_SYM]);;

let RH_TENSOR_RATE_POWER_PAIR_SUB = prove
 (`!(k:A ring) (X:C->bool) f g h c.
        FINITE X /\ c IN ring_carrier k /\
        (!x. x IN X ==> f x IN ring_carrier k /\ g x IN ring_carrier k /\
                        h x IN ring_carrier k)
        ==> ring_sum k X
              (\x. ring_mul k (f x) (ring_sub k (g x) (ring_mul k c (h x)))) =
            ring_sub k (ring_sum k X (\x. ring_mul k (f x) (g x)))
              (ring_mul k c (ring_sum k X (\x. ring_mul k (f x) (h x)))) /\
            ring_sum k X
              (\x. ring_mul k (ring_sub k (g x) (ring_mul k c (h x))) (f x)) =
            ring_sub k (ring_sum k X (\x. ring_mul k (g x) (f x)))
              (ring_mul k c (ring_sum k X (\x. ring_mul k (h x) (f x))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[] THEN GEN_TAC THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  UNDISCH_TAC `(c:A) IN ring_carrier k` THEN RING_TAC);;

let RH_TENSOR_RATE_POWER_SPAN_CORE = prove
 (`!(k:A ring). field k
   ==> !X:C->bool. FINITE X
       ==> !(Is:B->bool) (w:B->C->A) (t:C->A).
              FINITE Is /\
              (!i x. i IN Is /\ x IN X ==> w i x IN ring_carrier k) /\
              (!x. x IN X ==> t x IN ring_carrier k) /\
              (!f. (!x. x IN X ==> f x IN ring_carrier k) /\
                   (!i. i IN Is ==> ring_sum k X (\x. ring_mul k (f x) (w i x)) = ring_0 k)
                   ==> ring_sum k X (\x. ring_mul k (f x) (t x)) = ring_0 k)
              ==> ?c. (!i. i IN Is ==> c i IN ring_carrier k) /\
                      !x. x IN X ==> ring_sum k Is (\i. ring_mul k (c i) (w i x)) = t x`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN X_GEN_TAC `w:B->C->A` THEN
  GEN_REWRITE_TAC (BINDER_CONV o BINDER_CONV) [IMP_CONJ] THEN
  GEN_REWRITE_TAC BINDER_CONV [RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; RING_SUM_CLAUSES] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\y:C. if y = x then ring_1 k else ring_0 (k:A ring)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MESON_TAC[RING_0; RING_1]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k X (\y. if y = x then (t:C->A) y else ring_0 k)` THEN
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LID; RING_MUL_LZERO; RING_SUM_DELTA_GEN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:B`; `Is:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `t:C->A` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ann"))) THEN
  SUBGOAL_THEN
   `(!x. x IN X ==> (w:B->C->A) j x IN ring_carrier k) /\
    (!i x. i IN Is /\ x IN X ==> w i x IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  (* On the functionals that annihilate the w i, i IN Is, the functional of  *)
  (* t is a multiple l of the functional of w j.                             *)
  SUBGOAL_THEN
   `?l. l IN ring_carrier k /\
        !f. (!x. x IN X ==> f x IN ring_carrier k) /\
            (!i. i IN Is
                 ==> ring_sum k X (\x. ring_mul k (f x) ((w:B->C->A) i x)) =
                     ring_0 k)
            ==> ring_sum k X (\x. ring_mul k (f x) ((t:C->A) x)) =
                ring_mul k l (ring_sum k X (\x. ring_mul k (f x) (w j x)))`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC
     `!f. (!x. x IN X ==> f x IN ring_carrier k) /\
          (!i. i IN Is
               ==> ring_sum k X (\x. ring_mul k (f x) ((w:B->C->A) i x)) =
                   ring_0 k)
          ==> ring_sum k X (\x. ring_mul k (f x) (w j x)) = ring_0 k`
    THENL
     [EXISTS_TAC `ring_0 k:A` THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_LZERO];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `f0:C->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?q. q IN ring_carrier k /\
          ring_mul k q (ring_sum k X
            (\x. ring_mul k ((f0:C->A) x) ((w:B->C->A) j x))) = ring_1 k`
    (X_CHOOSE_THEN `q:A` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qd"))) THENL
     [ASM_SMT_TAC[RING_INV; FIELD_MUL_LINV; RING_SUM];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul k q (ring_sum k X
                 (\x. ring_mul k ((f0:C->A) x) ((t:C->A) x)))` THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUM] THEN X_GEN_TAC `f:C->A` THEN STRIP_TAC THEN
    USE_THEN "ann" (MP_TAC o SPEC
     `\x:C. ring_sub k (f x) (ring_mul k (ring_mul k q (ring_sum k X
              (\x. ring_mul k (f x) ((w:B->C->A) j x)))) (f0 x))`) THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_POWER_PAIR_SUB; RING_SUB; RING_MUL; RING_SUM;
                 RING_MUL_RZERO; RING_SUB_REFL; RING_0] THEN
    MAP_EVERY (fun g -> MP_TAC(ISPECL [`k:A ring`; `X:C->bool`; g] RING_SUM))
     [`\x:C. ring_mul k (f x) ((t:C->A) x)`;
      `\x:C. ring_mul k (f0 x) ((t:C->A) x)`;
      `\x:C. ring_mul k (f x) ((w:B->C->A) j x)`;
      `\x:C. ring_mul k (f0 x) ((w:B->C->A) j x)`] THEN
    USE_THEN "qd" MP_TAC THEN UNDISCH_TAC `(q:A) IN ring_carrier k` THEN
    RING_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC
   `\x:C. ring_sub k ((t:C->A) x) (ring_mul k l ((w:B->C->A) j x))`) THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_POWER_PAIR_SUB; RING_SUB; RING_MUL; RING_SUM;
               RING_SUB_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. if i = j then l else (c:B->A) i` THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL] THEN
  SUBGOAL_THEN
   `ring_sum k Is (\i. ring_mul k (if i = j then l else (c:B->A) i)
                                  ((w:B->C->A) i x)) =
    ring_sum k Is (\i. ring_mul k (c i) (w i x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_MESON_TAC[]; ASM_SIMP_TAC[]] THEN
  RING_TAC THEN
  ASM_SIMP_TAC[RING_MUL]);;

let RH_TENSOR_RATE_POWER_COMPARISON_SPAN = prove
 (`!(k:A ring) (X:C->bool) (Is:B->bool) (w:B->C->A) (t:C->A).
        field k /\ FINITE X /\ FINITE Is /\
        (!i x. i IN Is /\ x IN X ==> w i x IN ring_carrier k) /\
        (!x. x IN X ==> t x IN ring_carrier k) /\
        (!f. (!x. x IN X ==> f x IN ring_carrier k) /\
             (!i. i IN Is ==> ring_sum k X (\x. ring_mul k (f x) (w i x)) = ring_0 k)
             ==> ring_sum k X (\x. ring_mul k (f x) (t x)) = ring_0 k)
        ==> ?c. (!i. i IN Is ==> c i IN ring_carrier k) /\
                !x. x IN X ==> ring_sum k Is (\i. ring_mul k (c i) (w i x)) = t x`,
  ASM_SMT_TAC[RH_TENSOR_RATE_POWER_SPAN_CORE]);;

let RH_TENSOR_RATE_POWER_COMPARISON_TICKET = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (s:S->bool) Bs c b x y.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\ ~(number_field l) /\
        FINITE s /\ ~(s = {}) /\
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
        tr_schanuel_tensor_price_dual_bound l Bs c b
          (tr_schanuel_tensor_price_obj_base l sg x) /\
        Bs SUBSET IMAGE (tr_schanuel_tensor_price_obj_base l sg)
                        {z | z IN rh_tensor_rate_objs k s /\
                             tr_schanuel_tensor_price_obj_res k y z}
        ==> ?m. &m <= &2 rpow b /\
                rh_tensor_rate_tensor_class_le k s (rh_tensor_rate_tensor_class k s x)
                  (rh_tensor_rate_tensor_class_mul k s (rh_tensor_rate_tensor_class_nat k s m)
                     (rh_tensor_rate_tensor_class k s y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
                (y:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_OBJS_OBJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (sg:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (k:A ring,l:B ring) sg` THEN
    REWRITE_TAC[RING_HOMOMORPHISM] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THENL
   [EXISTS_TAC `0` THEN ASM_SMT_TAC[RPOW_POS_LE; RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_ZERO;
     RH_TENSOR_RATE_TENSOR_CLASS_NONNEG; RH_TENSOR_RATE_TENSOR_CLASS_MUL_IN;
       RH_TENSOR_RATE_TENSOR_CLASS_NAT_IN; RH_TENSOR_RATE_TENSOR_CLASS_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_layout_supp (FST(x:(S)layout#(idx->A))) SUBSET s` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:(S)layout#(idx->A)) IN rh_tensor_rate_objs k s` THEN
    ASM_REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM; tr_schanuel_tensor_price_obj_supp];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP (ASSUME
    `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`)) THEN
  MP_TAC(ISPEC `x:(S)layout#(idx->A)` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`L:(S)layout`; `t:idx->A`] THEN DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
  UNDISCH_TAC `tr_schanuel_tensor_price_dual_bound l Bs c b
                 (tr_schanuel_tensor_price_obj_base l (sg:A->B) (L:(S)layout,t:idx->A))` THEN
  REWRITE_TAC[tr_schanuel_tensor_price_dual_bound] THEN
  DISCH_THEN(MP_TAC o SPECL [`L:(S)layout`; `\i. (sg:A->B) ((t:idx->A) i)`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[tr_schanuel_tensor_price_raw];
      REWRITE_TAC[tr_schanuel_tensor_price_obj_base; tr_schanuel_tensor_price_raw_base]];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_tests] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(idx->B)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `CARD(W:(idx->B)->bool)` THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> ?u. tr_schanuel_tensor_price_raw k (L:(S)layout,u) /\
                tr_schanuel_tensor_price_obj_res k (y:(S)layout#(idx->A))
                  (tr_schanuel_tensor_price_raw_obj k (L,u)) /\
                !i. i IN tr_tensor_layout_fmt L ==> (sg:A->B) (u i) = (w:idx->B) i`
  MP_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_RAW_UNBASE; RH_TENSOR_RATE_OBJS_OBJ];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `u:(idx->B)->idx->A`) THEN
  SUBGOAL_THEN `!w x. w IN W /\ x IN tr_tensor_layout_fmt (L:(S)layout)
                      ==> (u:(idx->B)->idx->A) w x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN tr_tensor_layout_fmt (L:(S)layout) ==> (t:idx->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (L:(S)layout)`; `W:(idx->B)->bool`;
                 `u:(idx->B)->idx->A`; `t:idx->A`] RH_TENSOR_RATE_POWER_COMPARISON_SPAN) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE] THEN ANTS_TAC THENL
   [X_GEN_TAC `f:idx->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\x. (sg:A->B) ((f:idx->A) x)` o
      check (fun th -> can (find_term ((=) `sg:A->B`)) (concl th) &&
                       can (find_term ((=) `W:(idx->B)->bool`)) (concl th) && is_forall (concl th) &&
                       can (find_term ((=) `t:idx->A`)) (concl th))) THEN
    ASM_SIMP_TAC[tr_schanuel_tensor_price_short_entry] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `w:idx->B` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `ring_sum l (tr_tensor_layout_fmt (L:(S)layout))
                        (\x. (sg:A->B) (ring_mul k ((f:idx->A) x) ((u:(idx->B)->idx->A) w x)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MP_TAC(ISPECL [`\x. ring_mul k ((f:idx->A) x) ((u:(idx->B)->idx->A) w x)`;
     `tr_tensor_layout_fmt (L:(S)layout)`] (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; o_DEF; RING_HOMOMORPHISM_0];
      SUBGOAL_THEN
   `ring_sum l (tr_tensor_layout_fmt (L:(S)layout)) (\x. ring_mul l ((sg:A->B) ((f:idx->A) x)) (sg ((t:idx->A) x))) =
    sg (ring_sum k (tr_tensor_layout_fmt L) (\x. ring_mul k (f x) (t x)))` SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> MP_TAC(ISPECL [`\x. ring_mul k ((f:idx->A) x) ((t:idx->A) x)`;
       `tr_tensor_layout_fmt (L:(S)layout)`] (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; o_DEF; RING_SUM_EQ; RING_HOMOMORPHISM_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_FIELD_HOM_MONO; ring_monomorphism; RING_SUM; RING_0;
    RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(idx->B)->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_tensor_rate_tensor_class_mul k s (rh_tensor_rate_tensor_class_nat k s (CARD(W:(idx->B)->bool)))
      (rh_tensor_rate_tensor_class k s (y:(S)layout#(idx->A))) =
    rh_tensor_rate_tensor_class_sum k s W (\w. rh_tensor_rate_tensor_class k s y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_tensor_class_sum; rh_tensor_rate_semiring_sum;
                rh_tensor_rate_tensor_class_nat] THEN
    FIRST_ASSUM(MP_TAC o ISPECL [`rh_tensor_rate_tensor_class k s (y:(S)layout#(idx->A))`] o
      MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TENSOR_RATE_SEMIRING_NAT_MUL)) THEN
    MP_TAC(ISPECL [`rh_tensor_rate_tensor_classes (k:A ring) (s:S->bool)`;
                   `rh_tensor_rate_tensor_class_zero (k:A ring) (s:S->bool)`;
                   `rh_tensor_rate_tensor_class_one (k:A ring) (s:S->bool)`;
                   `rh_tensor_rate_tensor_class_add (k:A ring) (s:S->bool)`;
                   `rh_tensor_rate_tensor_class_mul (k:A ring) (s:S->bool)`;
                   `rh_tensor_rate_tensor_class k s (y:(S)layout#(idx->A))`]
      (INST_TYPE [`:idx->B`,`:D`; `:(S)layout#(idx->A)->bool`,`:B`]
         RH_TENSOR_RATE_SEMIRING_ITLIST_CONST)) THEN
    ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_IN; LIST_OF_SET_PROPERTIES];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(ASSUME
    `tr_schanuel_tensor_price_raw_obj k (L:(S)layout,t:idx->A) = L,t`)] THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_LE_SUM; RH_TENSOR_RATE_TENSOR_CLASS_IN]THEN
  EXISTS_TAC `\w x. ring_mul k ((d:(idx->B)->A) w) ((u:(idx->B)->idx->A) w x)` THEN
  ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `w:idx->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`;
                 `tr_schanuel_tensor_price_raw_obj k (L:(S)layout,(\x. ring_mul k ((d:(idx->B)->A) w) ((u:(idx->B)->idx->A) w x)))`;
                 `y:(S)layout#(idx->A)`] RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RH_TENSOR_RATE_OBJS_RAW THEN ASM_SIMP_TAC[RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
    tr_schanuel_tensor_price_raw; RING_MUL; RH_TENSOR_RATE_RES_SCALAR]);;

let RH_TENSOR_RATE_POWER_COMPARISON_POWERS = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (s:S->bool) x y e.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\ ~(number_field l) /\
        FINITE s /\ ~(s = {}) /\
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
        ~(y = tr_schanuel_tensor_price_obj_zero k) /\
        tr_schanuel_tensor_price_asymptotic_order l
          {tr_schanuel_tensor_price_obj_base l sg x}
          {tr_schanuel_tensor_price_obj_base l sg y} /\
        &0 < e
        ==> ?N. !n. N <= n
                    ==> ?m. &m <= (&2 rpow e) pow n /\
                            rh_tensor_rate_tensor_class_le k s
                              (rh_tensor_rate_tensor_class_pow k s
                                 (rh_tensor_rate_tensor_class k s x) n)
                              (rh_tensor_rate_tensor_class_mul k s
                                 (rh_tensor_rate_tensor_class_nat k s m)
                                 (rh_tensor_rate_tensor_class_pow k s
                                    (rh_tensor_rate_tensor_class k s y) n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k /\
                (y:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_TENSOR_RATE_OBJS_OBJ]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_obj_base l (sg:A->B) (x:(S)layout#(idx->A)) IN
                tr_schanuel_tensor_price_obj l /\
                tr_schanuel_tensor_price_obj_base l sg (y:(S)layout#(idx->A)) IN
                tr_schanuel_tensor_price_obj l` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_obj_supp k (x:(S)layout#(idx->A)) SUBSET s /\
                tr_schanuel_tensor_price_obj_supp k (y:(S)layout#(idx->A)) SUBSET s`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_tensor_rate_objs; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `{tr_schanuel_tensor_price_obj_base l (sg:A->B) (x:(S)layout#(idx->A))}`;
                 `{tr_schanuel_tensor_price_obj_base l (sg:A->B) (y:(S)layout#(idx->A))}`;
                 `tr_schanuel_tensor_price_obj_base l (sg:A->B) (x:(S)layout#(idx->A))`;
                 `s:S->bool`] TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_ORDER_BUY) THEN
  ASM_SIMP_TAC[SING_SUBSET; IN_SING; TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_SUPP_BASE] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!m z. (m,z) IN IMAGE (tr_schanuel_tensor_price_base_pkt l (sg:A->B))
                        (tr_schanuel_tensor_price_packets k {y:(S)layout#(idx->A)})
                      ==> z IN tr_schanuel_tensor_price_obj l` ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE; tr_schanuel_tensor_price_base_pkt; tr_schanuel_tensor_price_packets;
                IN_ELIM_THM; PAIR_EQ] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_BASE_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`;
                 `IMAGE (tr_schanuel_tensor_price_base_pkt l (sg:A->B))
                    (tr_schanuel_tensor_price_packets k {y:(S)layout#(idx->A)})`;
                 `tr_schanuel_tensor_price_obj_base l (sg:A->B) (x:(S)layout#(idx->A))`;
                 `{tr_schanuel_tensor_price_obj_base l (sg:A->B) (y:(S)layout#(idx->A))}`]
    TR_SCHANUEL_TENSOR_PRICE_ASYMPTOTIC_SPAN_MASK) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RECEIVES_BASE; TR_SCHANUEL_TENSOR_PRICE_LIVE_BASE;
     TR_SCHANUEL_TENSOR_PRICE_LIVE_SINGLETON; IMAGE_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_rate] THEN
  DISCH_THEN(MP_TAC o SPECL [`&1`; `e:real`]) THEN ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num#((S)layout#(idx->B))->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `N:num`)))) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES; REAL_ADD_LID; REAL_MUL_LID] THEN DISCH_TAC THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_obj_pow k (x:(S)layout#(idx->A)) n IN rh_tensor_rate_objs k s /\
                tr_schanuel_tensor_price_obj_pow k (y:(S)layout#(idx->A)) n IN rh_tensor_rate_objs k s`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `sg:A->B`; `s:S->bool`;
                 `IMAGE (tr_schanuel_tensor_price_obj_base l (sg:A->B))
                    {z | z IN rh_tensor_rate_objs k s /\
                         tr_schanuel_tensor_price_obj_res k
                           (tr_schanuel_tensor_price_obj_pow k (y:(S)layout#(idx->A)) n) z}`;
                 `&n`; `e * &n`;
                 `tr_schanuel_tensor_price_obj_pow k (x:(S)layout#(idx->A)) n`;
                 `tr_schanuel_tensor_price_obj_pow k (y:(S)layout#(idx->A)) n`]
    RH_TENSOR_RATE_POWER_COMPARISON_TICKET) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_BASE_POW] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_PRUNE THEN
  EXISTS_TAC `tr_schanuel_tensor_price_words l (D:num#((S)layout#(idx->B))->bool) n` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN] THEN
  X_GEN_TAC `w:(S)layout#(idx->B)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `sg:A->B`;
                 `tr_schanuel_tensor_price_packets k {y:(S)layout#(idx->A)}`;
                 `D:num#((S)layout#(idx->B))->bool`; `n:num`]
    TR_SCHANUEL_TENSOR_PRICE_WORDS_BASE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_tensor_price_packets; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `w:(S)layout#(idx->B)`) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:(S)layout#(idx->A)` THEN
  MP_TAC(ISPECL [`k:A ring`; `{y:(S)layout#(idx->A)}`; `n:num`; `z:(S)layout#(idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_GOODS_OF_WORD) THEN
  ASM_SIMP_TAC[SING_SUBSET; tr_schanuel_tensor_price_packets; IN_ELIM_THM;
               TR_SCHANUEL_TENSOR_PRICE_COMPOSITION_SET_POW_SING; IN_SING] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `sg:A->B`; `z:(S)layout#(idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_SUPP_BASE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `sg:A->B`;
                 `tr_schanuel_tensor_price_obj_pow k (x:(S)layout#(idx->A)) n`]
    TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_SUPP_BASE) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN; TR_SCHANUEL_TENSOR_PRICE_MASK_OBJ_BASE_POW] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> is_eq (concl th) &&
    can (find_term ((=) `w:(S)layout#(idx->B)`)) (concl th) &&
    not (can (find_term ((=) `tr_schanuel_tensor_price_obj_supp:B ring->(S)layout#(idx->B)->S->bool`)) (concl th)))) THEN
  UNDISCH_TAC `(tr_schanuel_tensor_price_obj_pow k (x:(S)layout#(idx->A)) n) IN rh_tensor_rate_objs k s` THEN
  REWRITE_TAC[rh_tensor_rate_objs; IN_ELIM_THM] THEN ASM SET_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN ASM_SIMP_TAC[GSYM RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_POW] THEN SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_POS]]);;

let RH_TENSOR_RATE_POWER_COMPARISON_EPS = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (s:S->bool) ph x y e.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\ ~(number_field l) /\
        FINITE s /\ ~(s = {}) /\ rh_tensor_rate_is_point k s ph /\
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
        ~(y = tr_schanuel_tensor_price_obj_zero k) /\
        tr_schanuel_tensor_price_asymptotic_order l
          {tr_schanuel_tensor_price_obj_base l sg x}
          {tr_schanuel_tensor_price_obj_base l sg y} /\
        &0 < e
        ==> ph x <= &2 rpow e * ph y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_POWER_COMPARISON_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N + 1`)) THEN
  REWRITE_TAC[ARITH_RULE `N <= N + 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `N + 1` THEN
  REWRITE_TAC[ARITH_RULE `~(N + 1 = 0)`] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; RPOW_POS_LE; RH_TENSOR_RATE_POINT_NONNEG]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_TENSOR_RATE_POINT_VALUE_SPEC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
    `rh_tensor_rate_tensor_class_le:A ring->(S->bool)->((S)layout#(idx->A)->bool)->((S)layout#(idx->A)->bool)->bool`)) (concl th))) THEN
  ASM_SIMP_TAC[GSYM RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_POW] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `ph:(S)layout#(idx->A)->real`;
                 `rh_tensor_rate_tensor_class k s
                    (tr_schanuel_tensor_price_obj_pow k (x:(S)layout#(idx->A)) (N + 1))`;
                 `rh_tensor_rate_tensor_class_mul k s (rh_tensor_rate_tensor_class_nat k s m)
                    (rh_tensor_rate_tensor_class k s
                       (tr_schanuel_tensor_price_obj_pow k (y:(S)layout#(idx->A)) (N + 1)))`]
    RH_TENSOR_RATE_POINT_MONOTONE) THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_MUL_IN; RH_TENSOR_RATE_TENSOR_CLASS_NAT_IN;
               RH_TENSOR_RATE_TENSOR_CLASS_IN; RH_TENSOR_RATE_OBJS_CLAUSES] THEN
  UNDISCH_TAC `rh_tensor_rate_semiring_hom (rh_tensor_rate_tensor_classes k s)
      (rh_tensor_rate_tensor_class_zero k s) (rh_tensor_rate_tensor_class_one k s)
      (rh_tensor_rate_tensor_class_add k s) (rh_tensor_rate_tensor_class_mul k s)
      (rh_tensor_rate_point_value (k:A ring) (s:S->bool) ph)` THEN
  REWRITE_TAC[rh_tensor_rate_semiring_hom] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_NAT_IN; RH_TENSOR_RATE_TENSOR_CLASS_IN;
               RH_TENSOR_RATE_POINT_POW; RH_TENSOR_RATE_OBJS_CLAUSES] THEN
  MP_TAC(ISPECL [`rh_tensor_rate_tensor_classes (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_zero (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_one (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_add (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_tensor_class_mul (k:A ring) (s:S->bool)`;
                 `rh_tensor_rate_point_value (k:A ring) (s:S->bool) ph`]
    RH_TENSOR_RATE_SEMIRING_HOM_NAT) THEN
  ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING; rh_tensor_rate_semiring_hom;
               GSYM rh_tensor_rate_tensor_class_nat] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[]) THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SMT_TAC[REAL_POW_MUL; REAL_LE_RMUL; REAL_POW_LE; RH_TENSOR_RATE_POINT_NONNEG]);;

let RH_TENSOR_RATE_POWER_COMPARISON_COMPARE = prove
 (`!(k:A ring) (l:B ring) (sg:A->B) (s:S->bool) ph x y.
        field k /\ field l /\ ring_homomorphism (k,l) sg /\ ~(number_field l) /\
        FINITE s /\ ~(s = {}) /\ rh_tensor_rate_is_point k s ph /\
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
        ~(y = tr_schanuel_tensor_price_obj_zero k) /\
        tr_schanuel_tensor_price_asymptotic_order l
          {tr_schanuel_tensor_price_obj_base l sg x}
          {tr_schanuel_tensor_price_obj_base l sg y}
        ==> ph x <= ph y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!e. &0 < e ==> (ph:(S)layout#(idx->A)->real) x <= &2 rpow e * ph y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_TENSOR_RATE_POWER_COMPARISON_EPS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (ph:(S)layout#(idx->A)->real) y` ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_TENSOR_RATE_POINT_NONNEG]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(ph:(S)layout#(idx->A)->real) y = &0` THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `r = (ph:(S)layout#(idx->A)->real) x / ph y` THEN
  SUBGOAL_THEN `&0 < rh_tensor_rate_logb2 r` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_tensor_rate_logb2; LIB_RLOG_POS; LOG_POS_LT; REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `rh_tensor_rate_logb2 r / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 rpow (rh_tensor_rate_logb2 r / &2) < r` MP_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_RPOW_LOGB2; RPOW_MONO_LT; REAL_LT_RDIV_EQ]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LT_RDIV_EQ]);;
