(* ========================================================================= *)
(* Scale averaging: a mean on the positive reals (the scale factors) such    *)
(* that the mean of f is at most c as soon as f is at most c in weighted     *)
(* average on every dilate of one finite template, the weight being the      *)
(* factor itself.                                                            *)
(*                                                                           *)
(*   beal_wp_factor = {x | &0 < x}   the factors                             *)
(*   beal_wp_targets                 the bounded functions that are          *)
(*                                   nonnegative in weighted average on      *)
(*                                   every dilate of some finite template    *)
(*   BEAL_WP_PLUS                    the sum of two targets is a target      *)
(*   BEAL_WP_EXISTS_TARGETS          a mean on the factors that is           *)
(*                                   nonnegative on the targets exists       *)
(*   beal_wp_factor_mean             the factor mean                         *)
(*   BEAL_WP_FACTOR_MEAN, BEAL_WP_FACTOR_MEAN_TARGETS                        *)
(*                                   it is a mean on the factors and         *)
(*                                   nonnegative on the targets              *)
(*   BEAL_WP_FACTOR_MEAN_LE          the bound of the first paragraph        *)
(*                                                                           *)
(* Encoding (Beal/beal_mean_basic.ml).                                       *)
(* - The factors are the set beal_wp_factor of the positive reals; a         *)
(*   function on the factors is a function real->real of which only the      *)
(*   values at positive arguments matter; a mean on the factors is           *)
(*   m:(real->real)->real with beal_mean beal_wp_factor m. The weights of a  *)
(*   template are w with &0 < w j for j IN J.                                *)
(* - beal_wp_factor_mean is chosen by @; its two properties are              *)
(*   BEAL_WP_FACTOR_MEAN and BEAL_WP_FACTOR_MEAN_TARGETS, proved here from   *)
(*   BEAL_WP_EXISTS_TARGETS.                                                 *)
(* - The index set J of a template. In beal_wp_targets (an existential       *)
(*   inside a definition) J is a finite nonempty set of idx (in BEAL_WP_PLUS *)
(*   the product is ixprod). In BEAL_WP_FACTOR_MEAN_LE, where J is an        *)
(*   argument, J is a finite nonempty set of any type I                      *)
(*   (Beal/beal_window_price_protocol_bounds.ml takes a set of window        *)
(*   protocols): the proof transports the template to a set of idx with      *)
(*   beal_ix_code of Beal/beal_lib_ix.ml.                                    *)
(* - Membership in beal_wp_targets depends on the values at positive         *)
(*   arguments only.                                                         *)
(* Inputs: Beal/beal_mean_basic.ml (beal_mean, beal_mean_bdd),               *)
(* Beal/beal_mean_solve.ml (BEAL_MEAN_SOLVE, which the proofs of this file   *)
(* use), Beal/beal_lib_ix.ml (beal_ix_code, for BEAL_WP_FACTOR_MEAN_LE);     *)
(* from the prelude: ixprod and RH_PRICE_ARCH_SUM_IXPROD_LEMMA.              *)
(* Used in Beal/beal_window_price_candidate.ml (the frame: cold and warm     *)
(* prices are factor means of laboratory prices) and                         *)
(* Beal/beal_window_price_protocol_bounds.ml (BEAL_WP_FACTOR_MEAN_LE on the  *)
(* grid of a protocol).                                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_mean_basic.ml";;
needs "Beal/beal_mean_solve.ml";;
needs "Beal/beal_lib_ix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The factors: the positive reals *)
let beal_wp_factor = new_definition
 `beal_wp_factor = {x:real | &0 < x}`;;

(* The targets: the bounded functions that are nonnegative in weighted       *)
(* average on every dilate of some finite template                           *)
let beal_wp_targets = new_definition
 `beal_wp_targets =
    {f:real->real |
        beal_mean_bdd beal_wp_factor f /\
        ?(J:idx->bool) w.
           FINITE J /\ ~(J = {}) /\ (!j. j IN J ==> &0 < w j) /\
           !g. &0 < g ==> &0 <= sum J (\j. (g * w j) * f (g * w j))}`;;

let BEAL_WP_PLUS = prove
 (`!f h. f IN beal_wp_targets /\ h IN beal_wp_targets
         ==> (\x. f x + h x) IN beal_wp_targets`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_wp_targets; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `J1:idx->bool`
       (X_CHOOSE_THEN `u:idx->real` STRIP_ASSUME_TAC)))
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `J2:idx->bool`
       (X_CHOOSE_THEN `v:idx->real` STRIP_ASSUME_TAC)))) THEN
  ASM_SIMP_TAC[BEAL_MEAN_BDD_ADD] THEN
  MAP_EVERY EXISTS_TAC
   [`ixprod J1 J2`; `\p. (u:idx->real) (ixfst p) * v (ixsnd p)`] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
    RH_PRICE_ARCH_SUM_IXPROD_LEMMA; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
    REAL_LT_MUL] THEN
  X_GEN_TAC `g:real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_ADD_LDISTRIB; SUM_ADD] THEN
  MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!i:idx. g * (u i * (v:idx->real) j) = (g * v j) * u i`
     (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_MUL];
    MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_MUL]]);;

let BEAL_WP_EXISTS_TARGETS = prove
 (`?m. beal_mean beal_wp_factor m /\
       !f. f IN beal_wp_targets ==> &0 <= m f`,
  MATCH_MP_TAC BEAL_MEAN_SOLVE THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\x:real. &0` THEN
    REWRITE_TAC[beal_wp_targets; IN_ELIM_THM; BEAL_MEAN_BDD_CONST] THEN
    MAP_EVERY EXISTS_TAC [`{ixunit}`; `\j:idx. &1`] THEN
    REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY; REAL_LT_01; REAL_MUL_RZERO;
                SUM_0; REAL_LE_REFL];
    ASM_SMT_TAC[BEAL_WP_PLUS];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[beal_wp_targets; beal_wp_factor; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (X_CHOOSE_THEN `J:idx->bool`
         (X_CHOOSE_THEN `w:idx->real` STRIP_ASSUME_TAC)))
     ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN
    REWRITE_TAC[REAL_LT_01; REAL_MUL_LID] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`;
                REAL_NOT_LE] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`\j:idx. (w:idx->real) j * f (w j)`; `\j:idx. &0`;
                   `J:idx->bool`] SUM_LT_ALL) THEN
    ASM_SMT_TAC[SUM_0; REAL_LT_MUL; REAL_MUL_RNEG];
    SIMP_TAC[beal_wp_targets; IN_ELIM_THM]]);;

let beal_wp_factor_mean = new_definition
 `beal_wp_factor_mean =
    @m. beal_mean beal_wp_factor m /\
        !f. f IN beal_wp_targets ==> &0 <= m f`;;

(* The factor mean is a mean on the factors *)
let BEAL_WP_FACTOR_MEAN = prove
 (`beal_mean beal_wp_factor beal_wp_factor_mean`,
  ASM_SMT_TAC[BEAL_WP_EXISTS_TARGETS; beal_wp_factor_mean]);;

let BEAL_WP_FACTOR_MEAN_TARGETS = prove
 (`!f. f IN beal_wp_targets ==> &0 <= beal_wp_factor_mean f`,
  ASM_SMT_TAC[BEAL_WP_EXISTS_TARGETS; beal_wp_factor_mean]);;

let BEAL_WP_FACTOR_MEAN_LE = prove
 (`!f c (J:I->bool) w.
        beal_mean_bdd beal_wp_factor f /\
        FINITE J /\ ~(J = {}) /\ (!j. j IN J ==> &0 < w j) /\
        (!g. &0 < g
             ==> sum J (\j. (g * w j) * f (g * w j)) <=
                 sum J (\j. g * w j) * c)
        ==> beal_wp_factor_mean f <= c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `\x:real. c - f x` BEAL_WP_FACTOR_MEAN_TARGETS) THEN
  REWRITE_TAC[MATCH_MP BEAL_MEAN_SUB BEAL_WP_FACTOR_MEAN;
              MATCH_MP BEAL_MEAN_CONST BEAL_WP_FACTOR_MEAN] THEN
  ANTS_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  REWRITE_TAC[beal_wp_targets; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAN_BDD_SUB; BEAL_MEAN_BDD_CONST];
    ALL_TAC] THEN
  ABBREV_TAC `e = beal_ix_code (J:I->bool)` THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (e:I->idx) J`;
    `\x:idx. (w:I->real) (@j. j IN J /\ (e:I->idx) j = x)`] THEN
  SUBGOAL_THEN
   `!j:I. j IN J ==> (@j'. j' IN J /\ (e:I->idx) j' = e j) = j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_IX_CODE_INJ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `g:real` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhs o rand) SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[BEAL_IX_CODE_INJ]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  TRANS_TAC REAL_LE_TRANS `sum J (\j:I. (g * w j) * (c - f (g * w j)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[SUM_EQ]] THEN
  ASM_SIMP_TAC[REAL_SUB_LDISTRIB; SUM_SUB; SUM_RMUL;
    REAL_SUB_LE]);;

type_invention_error := false;;
