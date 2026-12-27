(* ========================================================================= *)
(* The existence of valid Gauss systems: a system with a core is valid (the  *)
(* empirical product formula for trials, from the product formula for the    *)
(* polynomial tensors of the batches at the finite stages, concentration,    *)
(* and the passage to the limit in the stage and in eps), and such a system  *)
(* exists over every algebraically closed field of characteristic 0 that is  *)
(* algebraic over Q.                                                         *)
(*                                                                           *)
(* The existence of Gauss systems is no constant: it is the theorem          *)
(* BEAL_GAUSS_EXISTENCE of this file, polymorphic in K and A. The files      *)
(* that use it have a needs line for this file and cite the theorem          *)
(* (Beal/beal_window_price_existence.ml). The system of the statement has    *)
(* the arena field beal_garena over A and samples that are codes of prices   *)
(* on it (the two abbreviations beal_gprice and beal_gsample of              *)
(* Beal/beal_gauss_constant_tensors.ml).                                     *)
(*                                                                           *)
(*   BEAL_GAUSS_PF_STAGE      the product formula for the stage at every     *)
(*                            large scale r                                  *)
(*   BEAL_GAUSS_EMPIRICAL_PF  the empirical product formula for a trial in a *)
(*                            system with a core                             *)
(*   BEAL_GAUSS_TORUS_BOUND   the bound of a polynomial on the unit torus,   *)
(*                            uniform in the embeddings                      *)
(*   BEAL_GAUSS_UNIFORM       the uniform archimedean bound of a trial       *)
(*   BEAL_GAUSS_BOUND         the bound of the mean loss                     *)
(*   BEAL_GAUSS_VALID         a system with a core is valid                  *)
(*   BEAL_GAUSS_EXISTENCE     a valid system exists                          *)
(*                                                                           *)
(* Encoding (systems, cores, validity: Beal/beal_gauss_system.ml,            *)
(* Beal/beal_gauss_core.ml, Beal/beal_gauss_valid.ml; trials,                *)
(* beal_gauss_trial_arch, beal_gauss_trial_dim: Beal/beal_gauss_trial.ml;    *)
(* beal_gauss_params, beal_gauss_polynomial_formula:                         *)
(* Beal/beal_gauss_polynomial_formula.ml; beal_gauss_trial_stage:            *)
(* Beal/beal_gauss_dominance.ml).                                            *)
(* - nu, X are sets nu, X:idx->bool with FINITE nu, FINITE X, ~(X = {}); a   *)
(*   trial is tt with beal_gauss_trial ka nu X tt; the index set of the      *)
(*   sign copies is a finite nonempty set J:Q->bool of any type and the      *)
(*   sign function is sn; the parameters are d:beal_gparams at the type idx  *)
(*   of the variables, with beal_gauss_params k d.                           *)
(* - BEAL_GAUSS_PF_STAGE: for all large r is eventually (\r. ..)             *)
(*   at_posinfinity; rows R on X are beal_cone_rows R /\                     *)
(*   beal_cone_rows_carrier R = X. The profiles of the stage and of the      *)
(*   price are partial applications.                                         *)
(* - BEAL_GAUSS_TORUS_BOUND: for a set nu:V->bool of any type; the           *)
(*   embedding is sg with ring_homomorphism (ka,complex_ring) sg; z is       *)
(*   constrained on nu.                                                      *)
(* - BEAL_GAUSS_UNIFORM: the sign copies are indexed by the type 1, J =      *)
(*   (:1), with the sign function \u v. F; the radius is \sg j. &0 and the   *)
(*   bound the constant function \sg. c.                                     *)
(* - BEAL_GAUSS_BOUND, BEAL_GAUSS_VALID: the conclusions are, letter for     *)
(*   letter, the conjunct on the bound of beal_gauss_system_valid            *)
(*   (BEAL_GAUSS_SYSTEM_VALID_BOUND) and the predicate itself.               *)
(* - That ka has characteristic 0, is algebraic over Q and is algebraically  *)
(*   closed is written as in Beal/beal_gauss_box.ml.                         *)
(* - The cost laws are theorems, not hypotheses: BEAL_GAUSS_PF_STAGE uses    *)
(*   BEAL_CONE_COSTS_CONCENTRATION and BEAL_CONE_COSTS_ORD_BATCH_LE of       *)
(*   Beal/beal_cone.ml.                                                      *)
(* - Typing hypotheses: beal_gauss_system k ka i S, the parameters, the      *)
(*   trial, the rows, the place.                                             *)
(* - BEAL_GAUSS_UNIFORM has FINITE X /\ ~(X = {}) and no hypothesis on k     *)
(*   and i (the bound is constant).                                          *)
(* Inputs: Beal/beal_gauss_valid.ml (beal_gauss_system_valid),               *)
(* Beal/beal_cone_costs.ml and Beal/beal_cone_costs_b.ml, Beal/beal_cone.ml  *)
(* (the cost laws), Beal/beal_gauss_dominance.ml (beal_gauss_trial_stage,    *)
(* BEAL_GAUSS_CORE_COLD_HOM, _PRICE_LE, _BOUNDED_PRICE, _BOUNDED_STAGE,      *)
(* _TENDSTO_STAGE; through it Beal/beal_gauss_tensor_trials.ml,              *)
(* Beal/beal_gauss_polynomial_formula.ml),                                   *)
(* Beal/beal_gauss_batch_arch.ml (BEAL_GAUSS_TRIAL_ARCH_BATCH; through it    *)
(* Beal/beal_gauss_sign.ml: BEAL_GAUSS_CORE_PF_SIGN),                        *)
(* Beal/beal_gauss_constant_tensors.ml (BEAL_GAUSS_EXISTS_CORE),             *)
(* Beal/beal_gauss_descent.ml (BEAL_GAUSS_EXISTS_ARCH, for                   *)
(* BEAL_GAUSS_TORUS_BOUND).                                                  *)
(* Used in Beal/beal_window_price_existence.ml (BEAL_GAUSS_EXISTENCE) and,   *)
(* through BEAL_GAUSS_SYSTEM_VALID_HOM, _NONNEG, _BDD, _BOUND, _PF, _PF_ANY, *)
(* in every file that uses valid systems.                                    *)
(* Proofs: BEAL_GAUSS_BOUND from BEAL_GAUSS_UNIFORM and                      *)
(* BEAL_GAUSS_EMPIRICAL_PF; BEAL_GAUSS_VALID from BEAL_GAUSS_CORE_COLD_HOM,  *)
(* _PRICE_LE, _BOUNDED_PRICE, BEAL_GAUSS_BOUND and BEAL_GAUSS_EMPIRICAL_PF;  *)
(* BEAL_GAUSS_EXISTENCE from BEAL_GAUSS_EXISTS_CORE and BEAL_GAUSS_VALID. In *)
(* BEAL_GAUSS_TORUS_BOUND, BEAL_GAUSS_EXISTS_ARCH is applied at the field    *)
(* ka itself with the map \y. ring_0 ka, whose composites with the           *)
(* homomorphisms into the complex numbers are all the same function, so that *)
(* the bound is one number. In BEAL_GAUSS_UNIFORM the constant is an upper   *)
(* bound (UPPER_BOUND_FINITE_SET_REAL) of the bounds of                      *)
(* BEAL_GAUSS_TORUS_BOUND over X and the format of the gears. Lemmas:        *)
(* BEAL_GAUSS_EXISTENCE_LIM_EPS; BEAL_GAUSS_EXISTENCE_RADIUS (the radius of  *)
(* a tuple of parameters, in Beal/beal_gauss_polynomial_formula.ml) and      *)
(* BEAL_GAUSS_EXISTENCE_LOSS (the loss as a function of the sample, in       *)
(* Beal/beal_gauss_valid.ml).                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_valid.ml";;
needs "Beal/beal_cone_costs.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_cone_costs_b.ml";;
needs "Beal/beal_gauss_dominance.ml";;
needs "Beal/beal_gauss_batch_arch.ml";;
needs "Beal/beal_gauss_constant_tensors.ml";;
needs "Beal/beal_gauss_descent.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The empirical product formula for a trial in a system with a core.        *)
(* ------------------------------------------------------------------------- *)

(* At every large scale r the product formula for the stage, with the loss   *)
(* eps and the archimedean term (1 + eps) M + dim                            *)
let BEAL_GAUSS_PF_STAGE = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) (J:Q->bool)
    sn d M R eps.
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        beal_gauss_params k d /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        FINITE J /\ ~(J = {}) /\
        beal_cone_rows R /\ beal_cone_rows_carrier R = X /\ &0 < eps /\
        beal_gauss_trial_arch k ka nu J tt i (beal_gauss_params_radius d) M sn
        ==> eventually
             (\r. beal_gauss_polynomial_formula k S d
                    (\sg. (&1 + eps) * M sg + beal_gauss_trial_dim tt)
                    (beal_gauss_trial_stage ka nu tt
                       (beal_gauss_system_arena S) R r)
                    (beal_gauss_trial_stage ka nu tt
                       (beal_gauss_system_arena S) R r
                       (beal_gauss_system_cold S) (beal_gauss_params_w d) -
                     eps))
             at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_COLD) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[beal_gauss_system_ring] o
    MATCH_MP BEAL_GAUSS_SYSTEM_ARENA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_CARRIER) THEN
  MP_TAC(ISPECL
   [`beal_gauss_system_cold (S:beal_gsys)`; `X:idx->bool`;
    `beal_gauss_trial_body (ka:A ring) nu tt (beal_gauss_system_arena S)
       (beal_gauss_system_cold (S:beal_gsys))
       (beal_gauss_params_w
         (d:((K->bool)->bool)#real#(idx->real)#((K->complex)->idx->real)#
            ((K->complex)->idx->real)#real))`;
    `R:beal_rows`; `eps:real`] BEAL_CONE_COSTS_CONCENTRATION) THEN
  ASM_SIMP_TAC[BEAL_GAUSS_TRIAL_BODY; BEAL_GAUSS_TRIAL_BODY_SEP] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `r:real` THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `s:idx->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(INST
   [`beal_gauss_params_radius
      (d:((K->bool)->bool)#real#(idx->real)#((K->complex)->idx->real)#
         ((K->complex)->idx->real)#real)`,`rho:(K->complex)->idx->real`]
   (SPEC_ALL BEAL_GAUSS_TRIAL_ARCH_BATCH)) THEN
  ASM_SIMP_TAC[beal_cone_fam_idx; beal_gauss_trial_typical] THEN
  DISCH_THEN(MP_TAC o SPEC `S:beal_gsys` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_GAUSS_CORE_PF_SIGN)) THEN
  ASM_SIMP_TAC[GSYM beal_cone_fam_idx; BEAL_GAUSS_TRIAL_BATCH_TAPE_INT;
               BEAL_GAUSS_TRIAL_BATCH_TAPE_NE] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[TAUT
   `a /\ b /\ c /\ d /\ p /\ q ==> r <=> p ==> a /\ b /\ c /\ d /\ q ==> r`]
   BEAL_GAUSS_POLYNOMIAL_FORMULA_TRANSFER)) THEN
  MAP_EVERY EXISTS_TAC [`ka:A ring`; `i:K->A`] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; BEAL_GAUSS_CORE_BOUNDED_STAGE] THEN
  ASM_SMT_TAC[BEAL_GAUSS_CORE_BOUNDED_POLY; BEAL_GAUSS_MEM_INT_POLY;
    BEAL_GAUSS_TRIAL_BATCH_TAPE_INT; beal_cone_fam_idx; beal_gauss_system_ring;
    beal_gauss_system_poly_prof; beal_gauss_trial_stage;
    BEAL_GAUSS_TRIAL_BATCH_TAPE_ORD; BEAL_CONE_COSTS_ORD_BATCH_LE;
    BEAL_GAUSS_TRIAL_BODY; beal_cone_fam_lay]);;

(* The limit of (1 + e) m + c as e tends to 0 from above (for                *)
(* BEAL_GAUSS_EMPIRICAL_PF)                                                  *)
let BEAL_GAUSS_EXISTENCE_LIM_EPS = prove
 (`!m c. ((\e. (&1 + e) * m + c) ---> m + c)
         (atreal (&0) within {e | &0 < e})`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC REALLIM_ATREAL_WITHINREAL THEN
  SUBGOAL_THEN `m + c = (&1 + &0) * m + c` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REALLIM_ADD; REALLIM_CONST; REALLIM_RMUL; REALLIM_ATREAL_ID]);;

let BEAL_GAUSS_EMPIRICAL_PF = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) (J:Q->bool)
    sn d M.
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        beal_gauss_params k d /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        FINITE J /\ ~(J = {}) /\
        beal_gauss_trial_arch k ka nu J tt i (beal_gauss_params_radius d) M sn
        ==> beal_gauss_polynomial_formula k S d
              (\sg. M sg + beal_gauss_trial_dim tt)
              (beal_gauss_trial_price ka nu tt (beal_gauss_system_arena S))
              (beal_gauss_system_cold_price ka nu S tt
                 (beal_gauss_params_w d))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_GAUSS_PF_EPS THEN
  MAP_EVERY EXISTS_TAC
   [`ka:A ring`; `i:K->A`;
    `\(e:real) (sg:K->complex).
        (&1 + e) * M sg + beal_gauss_trial_dim (tt:beal_gtrial)`] THEN
  ASM_REWRITE_TAC[BEAL_GAUSS_EXISTENCE_LIM_EPS] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `R:beal_rows` (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))
   (SPEC `beal_gauss_trial_env (tt:beal_gtrial)` BEAL_CONE_ENV_ROWS_EXISTS) THEN
  SUBGOAL_THEN `beal_cone_rows_carrier R = X` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ROWS_ENV; BEAL_GAUSS_TRIAL_ENV];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_COLD) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[beal_gauss_system_ring] o
    MATCH_MP BEAL_GAUSS_SYSTEM_ARENA) THEN
  MP_TAC(INST [`e:real`,`eps:real`] (SPEC_ALL BEAL_GAUSS_PF_STAGE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] BEAL_GAUSS_PF_LIMIT)) THEN
  MAP_EVERY EXISTS_TAC [`ka:A ring`; `i:K->A`] THEN
  ASM_SIMP_TAC[TRIVIAL_LIMIT_AT_POSINFINITY; REALLIM_CONST; REALLIM_SUB;
    beal_gauss_system_cold_price; BEAL_GAUSS_TRIAL_TENDSTO_STAGE;
    BEAL_GAUSS_CORE_TENDSTO_STAGE]);;

(* ------------------------------------------------------------------------- *)
(* The uniform archimedean bound of a trial on the unit torus, and the bound *)
(* of the mean loss.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_TORUS_BOUND = prove
 (`!(ka:A ring) (nu:V->bool) P.
        field ka /\ ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x) /\
        P IN ring_carrier (poly_ring ka nu)
        ==> ?c. !sg z. ring_homomorphism (ka,complex_ring) sg /\
                       (!j. j IN nu ==> norm (z j) = &1)
                       ==> norm (poly_extend (ka,complex_ring) sg z P) <=
                           exp c`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `D = {d:V->num | ~((P:(V->num)->A) d = ring_0 ka)}` THEN
  SUBGOAL_THEN
   `FINITE (D:(V->num)->bool) /\ (!d. d IN D ==> monomial (nu:V->bool) d) /\
    (!d. ~((P:(V->num)->A) d = ring_0 ka) ==> d IN D) /\
    (!d. P d IN ring_carrier ka)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SMT_TAC[POLY_MONOMIALS_FINITE; POLY_MONOMIALS;
     POLY_MONOMIAL_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPEC `D:(V->num)->bool` BEAL_CONE_PRICE_FINITE_IDX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `dd:idx->V->num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `ka:A ring`; `\y:A. ring_0 (ka:A ring)`; `J:idx->bool`;
    `\j:idx. (P:(V->num)->A) (dd j)`] BEAL_GAUSS_EXISTS_ARCH) THEN
  ASM_REWRITE_TAC[beal_gauss_arch] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:(A->complex)->real`) THEN
  EXISTS_TAC
   `(M:(A->complex)->real)
      (RESTRICTION (ring_carrier (ka:A ring)) (\y:A. Cx(&0)))` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sg:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(sg:A->complex) (ring_0 ka) = Cx(&0)` SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; COMPLEX_RING_CLAUSES]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `complex_ring`; `nu:V->bool`; `P:(V->num)->A`;
    `D:(V->num)->bool`; `sg:A->complex`; `z:V->complex`]
   BEAL_GAUSS_EXPAND) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[COMPLEX_RING_SUM] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum D (\d:V->num. norm ((sg:A->complex) (P d)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `d:V->num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `nu:V->bool`; `norm:complex->real`; `z:V->complex`;
      `\j:V. &0`; `d:V->num`] BEAL_GAUSS_MON_RADIUS) THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_NORM_CX; REAL_ABS_NUM;
      COMPLEX_NORM_MUL; REAL_EXP_0; beal_gauss_wt; REAL_MUL_RZERO; SUM_0;
      REAL_MUL_LID; REAL_LE_REFL];
    SUBGOAL_THEN `D = IMAGE (dd:idx->V->num) J` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[SUM_IMAGE_LE; NORM_POS_LE; o_DEF]]);;

(* The uniform bound of a trial: the sign copies are indexed by the type 1 *)
let BEAL_GAUSS_UNIFORM = prove
 (`!(k:K ring) (ka:A ring) (i:K->A) nu X (tt:beal_gtrial).
        field ka /\ ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x) /\
        FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt
        ==> ?c. beal_gauss_trial_arch k ka nu (:1) tt i
                  (\sg j. &0) (\sg. c) (\(u:1) (v:idx). F)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_TRIAL_FIN_S) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[beal_cone_fam] o
    MATCH_MP BEAL_GAUSS_TRIAL_GEARS) THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
   (GENL [`x:idx`; `kk:idx`] (ISPECL
     [`ka:A ring`; `nu:idx->bool`;
      `beal_cone_fam_coeff (beal_gauss_trial_gears (ka:A ring) nu tt) x kk`]
     BEAL_GAUSS_TORUS_BOUND))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:idx->idx->real` (LABEL_TAC "cc")) THEN
  MP_TAC(ISPECL
   [`\(x:idx,kk:idx). (cc:idx->idx->real) x kk`;
    `(X:idx->bool) CROSS
     beal_cone_fam_idx (beal_gauss_trial_gears (ka:A ring) nu tt)`]
   UPPER_BOUND_FINITE_SET_REAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; beal_cone_fam_idx; TR_TENSOR_LAYOUT_FINITE];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS]] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[beal_gauss_trial_arch; REAL_EXP_0;
    ETA_AX] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `\(j:1) (x:idx). (c:real)` THEN REWRITE_TAC[IN_UNIV] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "cc" (MP_TAC o SPECL
     [`x:idx`; `ixfun (beal_gauss_trial_s (tt:beal_gtrial)) (kk:idx->idx)`]) THEN
    ASM_SIMP_TAC[BEAL_GAUSS_TENSOR_TRIALS_GEARS_IDX; TR_BASIC_IXFUN_IN_IXPI] THEN
    DISCH_THEN(MP_TAC o SPECL [`sg:A->complex`; `z:idx->complex`]) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b /\ e <= c ==> b <= e ==> a <= c`) THEN
    ASM_SMT_TAC[REAL_EXP_MONO_LE; BEAL_GAUSS_BATCH_ARCH_GEARS_NORM; PRODUCT_EQ;
      TR_BASIC_IXAPP_IXFUN; BEAL_GAUSS_TENSOR_TRIALS_GEARS_IDX;
        TR_BASIC_IXFUN_IN_IXPI];
    ASM_SIMP_TAC[UNIV_1; SUM_SING; CARD_SING; REAL_DIV_1; SUM_CONST;
      REAL_FIELD `~(n = &0) ==> (n * x) / n = x`; REAL_OF_NUM_EQ; CARD_EQ_0;
      REAL_LE_REFL]]);;

(* The bound of the mean loss, a conjunct of beal_gauss_system_valid (from   *)
(* BEAL_GAUSS_UNIFORM and BEAL_GAUSS_EMPIRICAL_PF at the parameters          *)
(* ({v},t,w,(\sg. w),(\sg. w),&0))                                           *)
let BEAL_GAUSS_BOUND = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys) nu X (tt:beal_gtrial) v.
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x) /\
        FINITE nu /\ FINITE X /\ ~(X = {}) /\ beal_gauss_trial ka nu X tt /\
        v IN tr_arith_fin_place k
        ==> ?C. !w t. &0 < t
                      ==> beal_gauss_system_mean S v t
                            (beal_gauss_system_loss ka nu S tt w v t) <=
                          t * C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_NUMBER_FIELD) THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
  EXISTS_TAC `(c + beal_gauss_trial_dim (tt:beal_gtrial)) /
              tr_arith_place_weight (k:K ring) (INR v)` THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `i:K->A`; `S:beal_gsys`; `nu:idx->bool`;
    `X:idx->bool`; `tt:beal_gtrial`; `(:1)`; `\(u:1) (v:idx). F`;
    `({v:K->bool}),(t:real),(w:idx->real),
     (\sg:K->complex. (w:idx->real)),(\sg:K->complex. (w:idx->real)),&0`;
    `\sg:K->complex. (c:real)`] BEAL_GAUSS_EMPIRICAL_PF) THEN
  ASM_REWRITE_TAC[BEAL_GAUSS_PARAMS_CLAUSES; SING_SUBSET; REAL_LE_REFL;
    UNIV_NOT_EMPTY; FINITE_1; FINITE_SING; BEAL_GAUSS_EXISTENCE_RADIUS;
    REAL_SUB_REFL; REAL_ADD_RID; real_div; REAL_MUL_LZERO;
    beal_gauss_polynomial_formula; SUM_SING; BEAL_GAUSS_EXISTENCE_LOSS;
    GSYM beal_gauss_system_cold_price] THEN
  ASM_SIMP_TAC[SUM_CONST; FINITE_COMPLEX_EMBEDDINGS; REAL_OF_NUM_EQ; CARD_EQ_0;
    COMPLEX_EMBEDDINGS_NONEMPTY; TR_ARITH_PLACE_WEIGHT_POS; tr_arith_place;
    IN_UNION; FUN_IN_IMAGE; REAL_LE_RDIV_EQ;
    REAL_FIELD `~(n = &0) ==> (n * x) * inv n = x`;
    REAL_ARITH `t * z * inv w = (t * z) / w`] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Validity, and the existence of valid systems.                             *)
(* ------------------------------------------------------------------------- *)

(* A system with a core is valid (from BEAL_GAUSS_CORE_COLD_HOM, _PRICE_LE,  *)
(* _BOUNDED_PRICE, BEAL_GAUSS_BOUND and BEAL_GAUSS_EMPIRICAL_PF)             *)
let BEAL_GAUSS_VALID = prove
 (`!(k:K ring) (ka:A ring) i (S:beal_gsys).
        beal_gauss_system k ka i S /\ beal_gauss_core k ka i S /\
        ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x)
        ==> beal_gauss_system_valid k ka i S`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_gauss_system_valid] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_GAUSS_CORE_COLD_HOM];
    ASM_SMT_TAC[beal_gauss_system_loss; BEAL_GAUSS_CORE_PRICE_LE];
    REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_GAUSS_EXISTENCE_LOSS] THEN
    MATCH_MP_TAC BEAL_MEAN_BDD_SUB THEN ASM_SMT_TAC[BEAL_MEAN_BDD_CONST;
      BEAL_GAUSS_CORE_BOUNDED_PRICE; beal_gauss_bounded];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_GAUSS_BOUND];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `ka:A ring`; `i:K->A`; `S:beal_gsys`; `nu:idx->bool`;
      `X:idx->bool`; `tt:beal_gtrial`; `J:idx->bool`; `sn:idx->idx->bool`;
      `(V:(K->bool)->bool),(t:real),(w:idx->real),
       (w1:(K->complex)->idx->real),(w2:(K->complex)->idx->real),(q:real)`;
      `M:(K->complex)->real`] BEAL_GAUSS_EMPIRICAL_PF) THEN
    ASM_REWRITE_TAC[BEAL_GAUSS_PARAMS_CLAUSES; beal_gauss_polynomial_formula;
      BEAL_GAUSS_EXISTENCE_RADIUS; BEAL_GAUSS_EXISTENCE_LOSS;
      beal_gauss_system_cold_price]]);;

(* The existence of Gauss systems                                            *)
let BEAL_GAUSS_EXISTENCE = prove
 (`!(k:K ring) (ka:A ring) i.
        number_field k /\ algebraically_closed_field ka /\
        ring_char ka = 0 /\
        (!x. x IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I x) /\
        ring_homomorphism (k,ka) i
        ==> ?S:((A->beal_garena)#(real->num->beal_garena))#beal_gprice#
               ((K->bool)->real->beal_gsample->bool)#
               ((K->bool)->real->beal_gsample->beal_gprice)#
               ((K->bool)->real->(beal_gsample->real)->real).
              beal_gauss_system k ka i S /\ beal_gauss_system_valid k ka i S`,
  ASM_SMT_TAC[BEAL_GAUSS_EXISTS_CORE; BEAL_GAUSS_VALID]);;

type_invention_error := false;;
