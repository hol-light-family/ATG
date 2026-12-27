(* ========================================================================= *)
(* The energy discount of a monomial in the scaled inputs of a convolution   *)
(* gate by synthesis in a closed leg (BEAL_SEGRE_SYNTHESIZE of               *)
(* Beal/beal_segre_content.ml), the exact lift of the convolution to the     *)
(* arena of a scaled model, the trial legs of a mesh (the powers of the      *)
(* scaled inputs together with the discounted powers of the lifted           *)
(* convolution coefficients) and their monomial bonus, the hypothesis        *)
(* beal_deg_bonus of the Segre bound (BEAL_DEG_SEGRE_THEORY_BOUND,           *)
(* Beal/beal_degree_segre.ml).                                               *)
(*                                                                           *)
(*   beal_segre_at f                   the family on bool#num of a family f  *)
(*                                     on the codes                          *)
(*   beal_segre_conv_lift Z n z m      the exact lift of the convolution     *)
(*   beal_segre_mesh_trial_legs Z M n  the trial legs                        *)
(*   BEAL_SEGRE_CLOSED_DISCOUNT        the discount of a monomial in a       *)
(*                                     closed leg                            *)
(*   BEAL_SEGRE_SCALED_COEFF           the coefficients of a scaled family   *)
(*   BEAL_SEGRE_HAS_POWER_TERM         a scaled term is in the sum of the    *)
(*                                     power legs of the scaled terms        *)
(*   BEAL_SEGRE_BONUS_AT_LINE          the discounted monomial is in the sum *)
(*                                     of the power legs of the scaled       *)
(*                                     inputs and of the scaled coefficients *)
(*   BEAL_SEGRE_CONV_LIFT_SPEC         the lift is in beal_lm_s (..) and its *)
(*                                     reduction is the coefficient of the   *)
(*                                     assignment                            *)
(*   BEAL_SEGRE_MESH_TRIAL_LEGS        the typing of the trial legs          *)
(*   BEAL_SEGRE_MESH_BONUS             the monomial bonus of the trial legs  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The index set of the inputs (pairs of a truth value and a number below  *)
(*   n) is the set of codes ixprod (ixnums 2) (ixnums n), false = Ixn 0,     *)
(*   true = Ixn 1, as in Beal/beal_degree_degree_bound.ml: the exponents of  *)
(*   a monomial are k:idx->num, the Segre count is                           *)
(*   beal_deg_segre_count n k, the product over the index set is             *)
(*   ring_product over the set of codes, and a family of functions on X is   *)
(*   z:idx->idx->A, used at the codes (the first argument) and on the        *)
(*   assignment set X (the second).                                          *)
(* - beal_segre_coeff (Beal/beal_segre_coefficients.ml) takes a family on    *)
(*   bool#num: beal_segre_at f is that family for a family f on the codes,   *)
(*   beal_segre_at f (b,i) = f (ixpair (if b then Ixn 1 else Ixn 0) (Ixn i)) *)
(*   (BEAL_SEGRE_AT_PAIR). The file does not use beal_segre_dec of           *)
(*   Beal/beal_segre_laws.ml (that file loads the probe calculus):           *)
(*   beal_segre_dec n x =                                                    *)
(*   beal_segre_at (ixapp (ixprod (ixnums 2) (ixnums n)) x) is               *)
(*   BEAL_SEGRE_DEC_AT of Beal/beal_segre_trial.ml.                          *)
(* - The coefficient of a family of functions on X is the coefficient at     *)
(*   every point,                                                            *)
(*   \w. beal_segre_coeff (beal_cone_pm_ring L) n                            *)
(*         (beal_segre_at (\c. z c w)) i;                                    *)
(*   the multiple of f by a scalar a is \w. ring_mul (ring) a (f w); a leg   *)
(*   is the set M of its functions (Beal/beal_cone_leg.ml); the sums of legs *)
(*   are beal_cone_leg_sum over the set of codes and over                    *)
(*   {j | j < 2 * n - 1}.                                                    *)
(* - A scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z       *)
(*   (k:K ring the number field; an output index is m); a total index is     *)
(*   z:beal_sm_iota; the laboratory is beal_sm_lab Z (FST z), its price      *)
(*   model beal_lm_pm (..), the stage ring is                                *)
(*   beal_sm_r Z z = beal_lm_r (beal_sm_lab Z (FST z)) (SND z).              *)
(*   The definitions of beal_segre_conv_lift and beal_segre_mesh_trial_legs  *)
(*   are written with the constants of the local model at FST z, SND z, the  *)
(*   form of the definitions of Beal/beal_degree_degree_bound.ml             *)
(*   (beal_deg_plain, beal_deg_legs, beal_deg_bonus at L = beal_sm_lab Z),   *)
(*   so that BEAL_SEGRE_MESH_BONUS is syntactically the hypothesis           *)
(*   beal_deg_bonus of BEAL_DEG_SEGRE_THEORY_BOUND at                        *)
(*   s = beal_segre_mesh_s M, e = beal_segre_mesh_e M, b = beal_sm_b Z.      *)
(* - beal_segre_conv_lift Z n z m is an observation idx->B on the codes of   *)
(*   the assignments,                                                        *)
(*   ixpi (ixprod (ixnums 2) (ixnums n)) (\c. ring_carrier (beal_sm_r Z z)); *)
(*   the coordinate of x at the code c is                                    *)
(*   ixapp (ixprod (ixnums 2) (ixnums n)) x c.                               *)
(* - beal_segre_mesh_trial_legs Z M n is a function of z and of the line     *)
(*   j:idx (used for j IN beal_segre_mesh_j M) with the typing               *)
(*   BEAL_SEGRE_MESH_TRIAL_LEGS (beal_deg_legs).                             *)
(* - BEAL_SEGRE_SCALED_COEFF is stated for an arbitrary ring r and a family  *)
(*   on bool#num.                                                            *)
(* - BEAL_SEGRE_CLOSED_DISCOUNT, BEAL_SEGRE_BONUS_AT_LINE: the typing of the *)
(*   family (values in the carrier on X) follows from the membership         *)
(*   hypotheses; BEAL_SEGRE_HAS_POWER_TERM: the index set is a finite set J  *)
(*   of any type.                                                            *)
(* - BEAL_SEGRE_BONUS_AT_LINE: the hypothesis on the coefficients is for all *)
(*   i:num.                                                                  *)
(* Lemmas: BEAL_SEGRE_AT_PAIR (unfolding); BEAL_SEGRE_BONUS_CODE_INJ,        *)
(* BEAL_SEGRE_BONUS_CODE_IN, BEAL_SEGRE_BONUS_CODES (the coding of the       *)
(* indices (b,i): injective, the codes of the indices, the index set as an   *)
(* image; the coding is that of Beal/beal_segre_laws.ml, which is not        *)
(* loaded).                                                                  *)
(* Proofs. BEAL_SEGRE_CLOSED_DISCOUNT applies BEAL_SEGRE_SYNTHESIZE in the   *)
(* ring product_ring X (\x. beal_cone_pm_ring L) of the functions on X with  *)
(* the subring {RESTRICTION X f | f IN M} of the closed leg                  *)
(* (BEAL_CONE_LEG_CLOSED_SUBRING_OF), reads the result at the points of X    *)
(* through the evaluation homomorphisms and reindexes the product from the   *)
(* indices (b,i) to the codes.                                               *)
(* Inputs: Beal/beal_segre_mesh.ml (the type beal_mesh, beal_segre_mesh_j,   *)
(* _s, _e, _so, BEAL_SEGRE_MESH_SPOS, _SOPOS);                               *)
(* Beal/beal_segre_coefficients.ml (beal_segre_coeff,                        *)
(* BEAL_SEGRE_MAP_COEFF_HOM); Beal/beal_scaled_model_rate.ml (through it     *)
(* Beal/beal_scaled_model.ml: beal_sm, and                                   *)
(* Beal/beal_degree_degree_bound.ml: beal_deg_plain, _legs, _bonus,          *)
(* _segre_count; through that Beal/beal_degree_power.ml: beal_cone_pm_scl,   *)
(* closed legs, power legs, sums of legs); Beal/beal_segre_content.ml        *)
(* (BEAL_SEGRE_SYNTHESIZE, for BEAL_SEGRE_CLOSED_DISCOUNT: there the family  *)
(* is on bool#num, the product over {z | SND z < n} and the count is         *)
(* written out; the reindexing by the codes is part of the proof of          *)
(* BEAL_SEGRE_CLOSED_DISCOUNT).                                              *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_segre_mesh.ml";;
needs "Beal/beal_segre_coefficients.ml";;
needs "Beal/beal_scaled_model_rate.ml";;
needs "Beal/beal_segre_content.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Families on the codes of the indices (b,i).                               *)
(* ------------------------------------------------------------------------- *)

(* The family on bool#num of a family on the codes *)
let beal_segre_at = new_definition
 `beal_segre_at (f:idx->B) =
    \p:bool#num. f (ixpair (if FST p then Ixn 1 else Ixn 0) (Ixn (SND p)))`;;

let BEAL_SEGRE_AT_PAIR = prove
 (`!(f:idx->B) b (i:num).
        beal_segre_at f (b,i) =
        f (ixpair (if b then Ixn 1 else Ixn 0) (Ixn i))`,
  REWRITE_TAC[beal_segre_at]);;

(* ------------------------------------------------------------------------- *)
(* Discount of a monomial by synthesis in a closed leg (a price model L).    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Lemmas of the proofs: the codes of the indices (b,i), i < n (the coding   *)
(* of Beal/beal_segre_laws.ml, which this file does not load).               *)
(* ------------------------------------------------------------------------- *)

(* The coding of the indices (b,i) is injective *)
let BEAL_SEGRE_BONUS_CODE_INJ = prove
 (`!p q:bool#num.
        ixpair (if FST p then Ixn 1 else Ixn 0) (Ixn (SND p)) =
        ixpair (if FST q then Ixn 1 else Ixn 0) (Ixn (SND q))
        ==> p = q`,
  ASM_SMT_TAC[TR_BASIC_IXPAIR]);;

(* The codes of the indices (b,i), i < n (BEAL_SEGRE_IX_IN of                *)
(* Beal/beal_segre_laws.ml)                                                  *)
let BEAL_SEGRE_BONUS_CODE_IN = prove
 (`!(n:num) b (i:num).
        ixpair (if b then Ixn 1 else Ixn 0) (Ixn i) IN
        ixprod (ixnums 2) (ixnums n) <=> i < n`,
  ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IN_IXNUMS]);;

(* The index set is the image of the indices (b,i), i < n *)
let BEAL_SEGRE_BONUS_CODES = prove
 (`!n:num.
        ixprod (ixnums 2) (ixnums n) =
        IMAGE (\p:bool#num. ixpair (if FST p then Ixn 1 else Ixn 0)
                                   (Ixn (SND p)))
              {p | SND p < n}`,
  GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
              TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXNUMS] THEN
  ASM_SMT_TAC[]);;

(* Energy discount by closed leg synthesis (z is the scaled input) *)
let BEAL_SEGRE_CLOSED_DISCOUNT = prove
 (`!(L:beal_pm) X M (n:num) e (z:idx->idx->A) (k:idx->num).
        beal_cone_price_model L /\ beal_cone_leg L X M /\
        beal_cone_leg_closed L X M /\
        (!c. c IN ixprod (ixnums 2) (ixnums n) ==> z c IN M) /\
        (!i:num. i < 2 * n - 1
                 ==> (\w. ring_mul (beal_cone_pm_ring L)
                            (beal_cone_pm_scl L (--e))
                            (beal_segre_coeff (beal_cone_pm_ring L) n
                               (beal_segre_at (\c. z c w)) i)) IN M)
        ==> (\w. ring_mul (beal_cone_pm_ring L)
                   (beal_cone_pm_scl L (--(e * &(beal_deg_segre_count n k))))
                   (ring_product (beal_cone_pm_ring L)
                      (ixprod (ixnums 2) (ixnums n))
                      (\c. ring_pow (beal_cone_pm_ring L) (z c w) (k c))))
            IN M`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `kr = beal_cone_pm_ring (L:beal_pm)` THEN
  ABBREV_TAC `d = beal_deg_segre_count n k` THEN
  ABBREV_TAC `PR = product_ring (X:idx->bool) (\x:idx. (kr:A ring))` THEN
  ABBREV_TAC `D = {RESTRICTION (X:idx->bool) (f:idx->A) | f IN M}` THEN
  SUBGOAL_THEN `(D:(idx->A)->bool) subring_of PR` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "PR"; "kr"] THEN
    MATCH_MP_TAC BEAL_CONE_LEG_CLOSED_SUBRING_OF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_pm_scl (L:beal_pm) (--e) IN ring_carrier kr /\
    beal_cone_pm_scl L (--(e * &d)) IN ring_carrier kr /\
    beal_cone_leg_submodule L X M /\
    (!f w. f IN M /\ w IN X ==> (f:idx->A) w IN ring_carrier kr)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_PM_SCL; BEAL_CONE_LEG_SUBMODULE;
     BEAL_CONE_LEG_SPANS_LEG_TYPED];
    ALL_TAC] THEN
  (* the inputs and the bonus factor in the ring of the functions on X *)
  ABBREV_TAC
   `xx = \p:bool#num. RESTRICTION (X:idx->bool)
            ((z:idx->idx->A)
               (ixpair (if FST p then Ixn 1 else Ixn 0) (Ixn (SND p))))` THEN
  ABBREV_TAC
   `rr = RESTRICTION (X:idx->bool)
           (\w:idx. beal_cone_pm_scl (L:beal_pm) (--e))` THEN
  MP_TAC(ISPECL
   [`PR:(idx->A)ring`; `D:(idx->A)->bool`; `n:num`;
    `xx:bool#num->idx->A`; `rr:idx->A`;
    `\p:bool#num. (k:idx->num)
        (ixpair (if FST p then Ixn 1 else Ixn 0) (Ixn (SND p)))`;
    `d:num`] BEAL_SEGRE_SYNTHESIZE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!b (i:num). i < n ==> (xx:bool#num->idx->A) (b,i) IN D`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["xx"; "D"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC
     `(z:idx->idx->A) (ixpair (if b then Ixn 1 else Ixn 0) (Ixn i))` THEN
    ASM_SIMP_TAC[BEAL_SEGRE_BONUS_CODE_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b (i:num). i < n ==> (xx:bool#num->idx->A) (b,i) IN ring_carrier PR`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[subring_of; SUBSET]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rr:idx->A) IN ring_carrier PR` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  (* the evaluation at a point of X is a ring homomorphism *)
  SUBGOAL_THEN
   `!w:idx. w IN X ==> ring_homomorphism (PR,(kr:A ring)) (\x. x w)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "d" THEN REWRITE_TAC[beal_deg_segre_count; LE_REFL]] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul PR (rr:idx->A) (beal_segre_coeff PR n xx i) =
      RESTRICTION X
       (\w. ring_mul kr (beal_cone_pm_scl (L:beal_pm) (--e))
              (beal_segre_coeff kr n (beal_segre_at (\c. z c w)) i))`
    SUBST1_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "D" THEN ASM_SMT_TAC[]] THEN
    EXPAND_TAC "PR" THEN ASM_REWRITE_TAC[PRODUCT_RING;
      RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
    BINOP_TAC THENL
     [EXPAND_TAC "rr" THEN ASM_REWRITE_TAC[RESTRICTION]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`PR:(idx->A)ring`; `kr:A ring`; `\x:idx->A. x (w:idx)`; `n:num`;
      `xx:bool#num->idx->A`; `i:num`] BEAL_SEGRE_MAP_COEFF_HOM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC BEAL_SEGRE_COEFF_CONGR THEN
    EXPAND_TAC "xx" THEN
    ASM_REWRITE_TAC[beal_segre_at; RESTRICTION];
    ALL_TAC] THEN
  EXPAND_TAC "D" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:idx->A` STRIP_ASSUME_TAC) THEN
  (* BEAL_CONE_PM_SHRINK with the power d of beal_cone_pm_scl L (--e) *)
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `M:(idx->A)->bool`;
    `\w:idx. ring_product kr (ixprod (ixnums 2) (ixnums n))
               (\c. ring_pow kr ((z:idx->idx->A) c w) (k c))`;
    `beal_cone_pm_scl (L:beal_pm) (--(e * &d))`;
    `ring_pow kr (beal_cone_pm_scl (L:beal_pm) (--e)) d`]
   BEAL_CONE_PM_SHRINK) THEN
  ASM_REWRITE_TAC[RING_PRODUCT] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POW; BEAL_CONE_PM_ULTRA;
     NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; BEAL_CONE_PM_FIELD; FIELD_NONTRIVIAL;
     BEAL_CONE_PM_AV_SCL; REAL_EXP_N];
    ALL_TAC] THEN
  (* the monomial is the function gg of the leg at every point of X *)
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
  MAP_EVERY EXISTS_TAC [`L:beal_pm`; `X:idx->bool`; `gg:idx->A`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `w:idx`) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:idx`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ev") THEN
  SUBGOAL_THEN `FINITE {p:bool#num | SND p < n}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(:bool) CROSS {i:num | i < n}` THEN
    SIMP_TAC[FINITE_CROSS; FINITE_BOOL; FINITE_NUMSEG_LT; SUBSET;
      FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:bool#num. p IN {p | SND p < n}
        ==> (xx:bool#num->idx->A) p IN ring_carrier PR`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM]; ALL_TAC] THEN
  (* the evaluation at w commutes with the product, the power and the      *)
  (* finite product                                                          *)
  USE_THEN "ev" (fun th -> ASM_SIMP_TAC(RING_POW :: RING_PRODUCT ::
    map (fun l -> BETA_RULE(MATCH_MP l th))
     [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
      RING_HOMOMORPHISM_PRODUCT])) THEN
  BINOP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "rr" THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  (* the product over the codes is the product over the indices (b,i) *)
  REWRITE_TAC[BEAL_SEGRE_BONUS_CODES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [SMT_TAC[BEAL_SEGRE_BONUS_CODE_INJ];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `p:bool#num` THEN
  DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  USE_THEN "ev" (fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
  EXPAND_TAC "xx" THEN ASM_REWRITE_TAC[RESTRICTION]);;

(* The coefficients of a family scaled by u, for a ring r *)
let BEAL_SEGRE_SCALED_COEFF = prove
 (`!(r:A ring) (n:num) (x:bool#num->A) u (j:num).
        u IN ring_carrier r /\
        (!b (i:num). i < n ==> x (b,i) IN ring_carrier r)
        ==> beal_segre_coeff r n (\p. ring_mul r u (x p)) j =
            ring_mul r (ring_pow r u 2) (beal_segre_coeff r n x j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_segre_coeff] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG_LT; RING_SUM; RING_POW] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_POW] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_0];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW] THEN
  SUBGOAL_THEN
   `(x:bool#num->A) (F,i) IN ring_carrier r /\ x (T,m) IN ring_carrier r`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `(u:A) IN ring_carrier r` THEN
  SPEC_TAC(`(x:bool#num->A) (T,m)`,`b:A`) THEN
  SPEC_TAC(`(x:bool#num->A) (F,i)`,`a:A`) THEN
  SPEC_TAC(`u:A`,`u:A`) THEN
  REWRITE_TAC[IMP_IMP] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; ring_pow] THEN RING_TAC);;

let BEAL_SEGRE_HAS_POWER_TERM = prove
 (`!(L:beal_pm) X (J:C->bool) (y:C->idx->A) s i.
        beal_cone_price_model L /\ FINITE X /\ FINITE J /\
        (!j x. j IN J /\ x IN X ==> y j x IN beal_cone_pm_int L) /\
        &0 <= s /\ i IN J
        ==> (\x. ring_mul (beal_cone_pm_ring L) (beal_cone_pm_scl L s)
                          (y i x)) IN
            beal_cone_leg_sum L X J
              (\j. beal_cone_leg_power L X
                     (\x. ring_mul (beal_cone_pm_ring L)
                                   (beal_cone_pm_scl L s) (y j x)))`,
  ASM_SMT_TAC[BEAL_CONE_LEG_SINGLE_LE_SUM; BEAL_CONE_LEG_POWER;
    BEAL_CONE_LEG_MEM_POWER; BEAL_CONE_PM_INT_SUBRING; subring_of;
    BEAL_CONE_PM_SCL_MEM_INT]);;

let BEAL_SEGRE_BONUS_AT_LINE = prove
 (`!(L:beal_pm) X (n:num) (x:idx->idx->A) s so' e (k:idx->num).
        beal_cone_price_model L /\ FINITE X /\
        (!c w. c IN ixprod (ixnums 2) (ixnums n) /\ w IN X
               ==> x c w IN beal_cone_pm_int L) /\
        (!(i:num) w.
            w IN X
            ==> beal_segre_coeff (beal_cone_pm_ring L) n
                  (beal_segre_at (\c. x c w)) i IN beal_cone_pm_int L) /\
        &0 <= s /\ &0 <= so' /\ so' = &2 * s - e
        ==> (\w. ring_mul (beal_cone_pm_ring L)
                   (beal_cone_pm_scl L (--(e * &(beal_deg_segre_count n k))))
                   (ring_product (beal_cone_pm_ring L)
                      (ixprod (ixnums 2) (ixnums n))
                      (\c. ring_pow (beal_cone_pm_ring L)
                             (ring_mul (beal_cone_pm_ring L)
                                (beal_cone_pm_scl L s) (x c w))
                             (k c)))) IN
            beal_cone_leg_add L X
              (beal_cone_leg_sum L X (ixprod (ixnums 2) (ixnums n))
                 (\c. beal_cone_leg_power L X
                        (\w. ring_mul (beal_cone_pm_ring L)
                               (beal_cone_pm_scl L s) (x c w))))
              (beal_cone_leg_sum L X {j:num | j < 2 * n - 1}
                 (\j. beal_cone_leg_power L X
                        (\w. ring_mul (beal_cone_pm_ring L)
                               (beal_cone_pm_scl L so')
                               (beal_segre_coeff (beal_cone_pm_ring L) n
                                  (beal_segre_at (\c. x c w)) j))))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ABBREV_TAC `kr = beal_cone_pm_ring (L:beal_pm)` THEN
  SUBGOAL_THEN `FINITE (ixprod (ixnums 2) (ixnums n))` ASSUME_TAC THENL
   [SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS]; ALL_TAC] THEN
  ABBREV_TAC
   `MA = beal_cone_leg_sum (L:beal_pm) X (ixprod (ixnums 2) (ixnums n))
           (\c. beal_cone_leg_power L X
                  (\w. ring_mul kr (beal_cone_pm_scl L s)
                                ((x:idx->idx->A) c w)))` THEN
  ABBREV_TAC
   `MB = beal_cone_leg_sum (L:beal_pm) X {j:num | j < 2 * n - 1}
           (\j. beal_cone_leg_power L X
                  (\w. ring_mul kr (beal_cone_pm_scl L (&2 * s - e))
                         (beal_segre_coeff kr n
                            (beal_segre_at (\c. (x:idx->idx->A) c w)) j)))` THEN
  SUBGOAL_THEN
   `beal_cone_leg (L:beal_pm) X MA /\ beal_cone_leg L X MB /\
    beal_cone_leg_closed L X MA /\ beal_cone_leg_closed L X MB`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["MA"; "MB"] THEN ASM_SIMP_TAC[BEAL_CONE_LEG_SUM;
      BEAL_CONE_LEG_CLOSED_SUM; FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER;
      BEAL_CONE_LEG_CLOSED_POWER];
    ALL_TAC] THEN
  ABBREV_TAC `MM = beal_cone_leg_add (L:beal_pm) X MA MB` THEN
  SUBGOAL_THEN
   `beal_cone_leg (L:beal_pm) X MM /\ beal_cone_leg_closed L X MM /\
    MA SUBSET MM /\ MB SUBSET MM`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_LEG_ADD; BEAL_CONE_LEG_CLOSED_ADD;
     BEAL_CONE_LEG_LE_ADD_LEFT; BEAL_CONE_LEG_LE_ADD_RIGHT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_pm`; `X:idx->bool`; `MM:(idx->A)->bool`; `n:num`; `e:real`;
    `\(c:idx) (w:idx). ring_mul kr (beal_cone_pm_scl (L:beal_pm) s)
                                ((x:idx->idx->A) c w)`;
    `k:idx->num`] BEAL_SEGRE_CLOSED_DISCOUNT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [(* the scaled inputs: MA SUBSET MM and BEAL_SEGRE_HAS_POWER_TERM *)
    X_GEN_TAC `c:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o check
      (fun th -> concl th = `(MA:(idx->A)->bool) SUBSET MM`)) THEN
    EXPAND_TAC "MA" THEN
    MP_TAC(ISPECL
     [`L:beal_pm`; `X:idx->bool`; `ixprod (ixnums 2) (ixnums n)`;
      `x:idx->idx->A`; `s:real`; `c:idx`] BEAL_SEGRE_HAS_POWER_TERM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the discounted coefficients: BEAL_SEGRE_SCALED_COEFF,                   *)
  (* BEAL_CONE_PM_SHRINK, MB SUBSET MM and BEAL_SEGRE_HAS_POWER_TERM         *)
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_cone_pm_scl (L:beal_pm) s IN ring_carrier kr /\
    beal_cone_pm_scl L (--e) IN ring_carrier kr /\
    beal_cone_pm_scl L (&2 * s - e) IN ring_carrier kr`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kr" THEN ASM_SIMP_TAC[BEAL_CONE_PM_SCL]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_CONE_LEG_SPANS_LEG_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`L:beal_pm`; `X:idx->bool`;
    `\w:idx. ring_mul kr
       (ring_mul kr (beal_cone_pm_scl (L:beal_pm) (--e))
                    (ring_pow kr (beal_cone_pm_scl L s) 2))
       (beal_segre_coeff kr n (beal_segre_at (\c. (x:idx->idx->A) c w)) i)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`L:beal_pm`; `X:idx->bool`; `MM:(idx->A)->bool`;
      `\w:idx. beal_segre_coeff kr n
                 (beal_segre_at (\c. (x:idx->idx->A) c w)) i`;
      `ring_mul kr (beal_cone_pm_scl (L:beal_pm) (--e))
                   (ring_pow kr (beal_cone_pm_scl L s) 2)`;
      `beal_cone_pm_scl (L:beal_pm) (&2 * s - e)`]
     BEAL_CONE_PM_SHRINK) THEN
    ASM_REWRITE_TAC[BEAL_SEGRE_COEFF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[BEAL_CONE_LEG_SUBMODULE; RING_MUL; RING_POW] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`kr:A ring`; `beal_cone_pm_av (L:beal_pm)`]
       ABSOLUTE_VALUE_MUL) THEN
      MP_TAC(ISPECL
       [`kr:A ring`; `beal_cone_pm_av (L:beal_pm)`;
        `beal_cone_pm_scl (L:beal_pm) s`; `2`] ABSOLUTE_VALUE_POW) THEN
      ASM_SMT_TAC[BEAL_CONE_PM_ULTRA; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
        BEAL_CONE_PM_FIELD; FIELD_NONTRIVIAL; RING_POW; BEAL_CONE_PM_AV_SCL;
        REAL_EXP_N; REAL_EXP_ADD];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o check
      (fun th -> concl th = `(MB:(idx->A)->bool) SUBSET MM`)) THEN
    EXPAND_TAC "MB" THEN
    MP_TAC(ISPECL
     [`L:beal_pm`; `X:idx->bool`; `{j:num | j < 2 * n - 1}`;
      `\(j:num) (w:idx). beal_segre_coeff kr n
                 (beal_segre_at (\c. (x:idx->idx->A) c w)) j`;
      `&2 * s - e`; `i:num`] BEAL_SEGRE_HAS_POWER_TERM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC `w:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`kr:A ring`; `n:num`; `beal_segre_at (\c. (x:idx->idx->A) c w)`;
    `beal_cone_pm_scl (L:beal_pm) s`; `i:num`] BEAL_SEGRE_SCALED_COEFF) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[BEAL_SEGRE_AT_PAIR] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_pm`;
      `(x:idx->idx->A) (ixpair (if b then Ixn 1 else Ixn 0) (Ixn i')) w`]
     BEAL_CONE_PM_MEM_INT) THEN
    ASM_SIMP_TAC[BEAL_SEGRE_BONUS_CODE_IN];
    ALL_TAC] THEN
  REWRITE_TAC[beal_segre_at] THEN ASM_SMT_TAC[RING_MUL_ASSOC; RING_POW;
    BEAL_SEGRE_COEFF]);;

(* ------------------------------------------------------------------------- *)
(* The exact convolution lift and the trial legs (a scaled model Z).         *)
(* ------------------------------------------------------------------------- *)

(* The exact convolution lift for the multi-input space *)
let beal_segre_conv_lift = new_definition
 `beal_segre_conv_lift (Z:beal_sm) (n:num) (z:beal_sm_iota) (m:num) =
    \x:idx. beal_segre_coeff
              (beal_cone_pm_ring (beal_lm_pm (beal_sm_lab Z (FST z)))) n
              (beal_segre_at
                 (\c. beal_lm_lift (beal_sm_lab Z (FST z)) (SND z)
                        (ixapp (ixprod (ixnums 2) (ixnums n)) x c))) m`;;

let BEAL_SEGRE_CONV_LIFT_SPEC = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (n:num) z (m:num) x.
        beal_sm_scaled_model k v kappa Z /\
        x IN ixpi (ixprod (ixnums 2) (ixnums n))
                  (\c. ring_carrier (beal_sm_r Z z))
        ==> beal_segre_conv_lift Z n z m x IN
            beal_lm_s (beal_sm_lab Z (FST z)) (SND z) /\
            beal_sm_red Z z (beal_segre_conv_lift Z n z m x) =
            beal_segre_coeff (beal_sm_r Z z) n
              (beal_segre_at (ixapp (ixprod (ixnums 2) (ixnums n)) x)) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `FST(z:beal_sm_iota)` o
    MATCH_MP BEAL_SM_LAB) THEN
  REWRITE_TAC[beal_segre_conv_lift; beal_sm_red] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_sm_r]) THEN REWRITE_TAC[beal_sm_r] THEN
  ABBREV_TAC `Lm:beal_lm = beal_sm_lab (Z:beal_sm) (FST(z:beal_sm_iota))` THEN
  ABBREV_TAC `i0 = SND(z:beal_sm_iota)` THEN
  ABBREV_TAC `kr = beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
  ABBREV_TAC
   `y = beal_segre_at
          (\c. beal_lm_lift (Lm:beal_lm) i0
                 (ixapp (ixprod (ixnums 2) (ixnums n)) x c))` THEN
  (* y: the lifted inputs, in beal_lm_s Lm i0 *)
  SUBGOAL_THEN
   `!b (j:num). j < n
        ==> ixapp (ixprod (ixnums 2) (ixnums n)) x
              (ixpair (if b then Ixn 1 else Ixn 0) (Ixn j)) IN
            ring_carrier (beal_lm_r (Lm:beal_lm) i0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_FINITE_IXPROD;
      TR_BASIC_FINITE_IXNUMS; BEAL_SEGRE_BONUS_CODE_IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b (j:num). j < n ==> (y:bool#num->B) (b,j) IN beal_lm_s (Lm:beal_lm) i0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[BEAL_SEGRE_AT_PAIR; BEAL_LM_LIFT_MEM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `Lm:beal_lm`;
    `i0:(B)beal_lm_iota`] BEAL_LM_S_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the coefficient is computed in the subring beal_lm_s Lm i0 *)
  MP_TAC(ISPECL
   [`subring_generated (kr:B ring) (beal_lm_s (Lm:beal_lm) i0)`;
    `kr:B ring`; `\a:B. a`; `n:num`; `y:bool#num->B`; `m:num`]
   BEAL_SEGRE_MAP_COEFF_HOM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INCLUSION; ETA_AX] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`subring_generated (kr:B ring) (beal_lm_s (Lm:beal_lm) i0)`; `n:num`;
    `y:bool#num->B`; `m:num`] BEAL_SEGRE_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[BEAL_LM_RED_OF_MEM] THEN
  (* BEAL_SEGRE_MAP_COEFF_HOM for beal_lm_pi Lm i0, BEAL_LM_RED_LIFT *)
  MP_TAC(ISPECL
   [`subring_generated (kr:B ring) (beal_lm_s (Lm:beal_lm) i0)`;
    `beal_lm_r (Lm:beal_lm) i0`; `beal_lm_pi (Lm:beal_lm) i0`; `n:num`;
    `y:bool#num->B`; `m:num`] BEAL_SEGRE_MAP_COEFF_HOM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_PI];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BEAL_SEGRE_COEFF_CONGR THEN
  MAP_EVERY X_GEN_TAC [`b:bool`; `j:num`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEAL_SEGRE_AT_PAIR; GSYM BEAL_LM_RED_OF_MEM] THEN
  EXPAND_TAC "y" THEN ASM_SIMP_TAC[BEAL_SEGRE_AT_PAIR; BEAL_LM_RED_LIFT]);;

(* The trial legs: input powers together with discounted exact-convolution   *)
(* powers                                                                    *)
let beal_segre_mesh_trial_legs = new_definition
 `beal_segre_mesh_trial_legs (Z:beal_sm) (M:beal_mesh) (n:num) =
    \(z:beal_sm_iota) (j:idx).
       beal_cone_leg_add (beal_lm_pm (beal_sm_lab Z (FST z)))
         (ixpi (ixprod (ixnums 2) (ixnums n))
               (\c. ring_carrier (beal_lm_r (beal_sm_lab Z (FST z)) (SND z))))
         (beal_deg_plain (beal_sm_lab Z) (beal_sm_b Z)
            (ixprod (ixnums 2) (ixnums n)) (\c. beal_segre_mesh_s M) z j)
         (beal_cone_leg_sum (beal_lm_pm (beal_sm_lab Z (FST z)))
            (ixpi (ixprod (ixnums 2) (ixnums n))
                  (\c. ring_carrier
                         (beal_lm_r (beal_sm_lab Z (FST z)) (SND z))))
            {m:num | m < 2 * n - 1}
            (\m. beal_cone_leg_power (beal_lm_pm (beal_sm_lab Z (FST z)))
                   (ixpi (ixprod (ixnums 2) (ixnums n))
                         (\c. ring_carrier
                                (beal_lm_r (beal_sm_lab Z (FST z)) (SND z))))
                   (\x. ring_mul
                          (beal_cone_pm_ring
                             (beal_lm_pm (beal_sm_lab Z (FST z))))
                          (beal_cone_pm_scl
                             (beal_lm_pm (beal_sm_lab Z (FST z)))
                             (beal_segre_mesh_so M j / beal_sm_b Z (FST z)))
                          (beal_segre_conv_lift Z n z m x))))`;;

(* The typing of the trial legs *)
let BEAL_SEGRE_MESH_TRIAL_LEGS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) M (n:num).
        beal_sm_scaled_model k v kappa Z
        ==> beal_deg_legs (beal_sm_lab Z) (beal_segre_mesh_j M)
              (ixprod (ixnums 2) (ixnums n))
              (beal_segre_mesh_trial_legs Z M n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `beal_sm_lab (Z:beal_sm)`;
    `beal_sm_b (Z:beal_sm)`; `beal_segre_mesh_j M`;
    `ixprod (ixnums 2) (ixnums n)`; `\c:idx. beal_segre_mesh_s M`]
   BEAL_DEG_PLAIN) THEN
  ASM_SIMP_TAC[beal_deg_legs; beal_segre_mesh_trial_legs; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_FINITE_IXNUMS] THEN
  DISCH_TAC THEN
  REPEAT GEN_TAC THEN ASM_SMT_TAC[BEAL_LM_PM;
    BEAL_CONE_LEG_ADD; BEAL_CONE_LEG_SUM; FINITE_NUMSEG_LT; BEAL_CONE_LEG_POWER;
    BEAL_DEG_INPUTS_FINITE; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS]);;

(* The hypothesis beal_deg_bonus of BEAL_DEG_SEGRE_THEORY_BOUND for the      *)
(* trial legs, with the gain e j / b * beal_deg_segre_count                  *)
let BEAL_SEGRE_MESH_BONUS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) M (n:num).
        beal_sm_scaled_model k v kappa Z
        ==> beal_deg_bonus (beal_sm_u Z) (beal_sm_lab Z) (beal_sm_b Z)
              (beal_segre_mesh_j M) (ixprod (ixnums 2) (ixnums n))
              (\c. beal_segre_mesh_s M)
              (beal_segre_mesh_trial_legs Z M n)
              (\w j q. beal_segre_mesh_e M j / beal_sm_b Z w *
                       &(beal_deg_segre_count n q))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_deg_bonus] THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
  X_GEN_TAC `z:beal_sm_iota` THEN REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`j:idx`; `q:idx->num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `FST(z:beal_sm_iota)` o
    MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `FST(z:beal_sm_iota)` o
    MATCH_MP BEAL_SM_B_POS) THEN
  REWRITE_TAC[beal_segre_mesh_trial_legs; beal_deg_plain; beal_deg_val_at;
              beal_segre_conv_lift] THEN
  (* BEAL_SEGRE_BONUS_AT_LINE at the assignment set, with the lifted inputs *)
  MATCH_MP_TAC BEAL_SEGRE_BONUS_AT_LINE THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`SND(z:beal_sm_iota)`] o MATCH_MP
    BEAL_LM_S_SUBRING) THEN
  ASM_SIMP_TAC[subring_of; SUBSET] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_PM];
    ASM_SMT_TAC[BEAL_DEG_INPUTS_FINITE; TR_BASIC_FINITE_IXPROD;
      TR_BASIC_FINITE_IXNUMS];
    ASM_SMT_TAC[BEAL_CONE_PM_MEM_INT; BEAL_LM_LIFT_MEM; BEAL_LM_LIFT_AV;
      TR_BASIC_IXAPP_IN_IXPI; TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS];
    MAP_EVERY X_GEN_TAC [`m:num`; `x:idx`] THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_SEGRE_CONV_LIFT_SPEC) THEN
    ASM_SIMP_TAC[beal_segre_conv_lift; beal_sm_r; BEAL_CONE_PM_MEM_INT;
      BEAL_LM_AV_LE_ONE_OF_MEM];
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; BEAL_SEGRE_MESH_SPOS];
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; BEAL_SEGRE_MESH_SOPOS];
    REWRITE_TAC[beal_segre_mesh_so; real_div] THEN REAL_ARITH_TAC]);;

type_invention_error := false;;
