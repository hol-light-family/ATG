(* ========================================================================= *)
(* The statement of pulse saturation. At the completed pulse, if copying b   *)
(* to (-1,1) is still expensive (the mirror budget                           *)
(* rh_resonance_setup_mirror_budget; the mirror estimate after splitting of  *)
(* the ERH paper), the joint finite-read cost of the pulse output has the    *)
(* saturation lower bound needed for the digit theorem, under explicit       *)
(* scale hypotheses.                                                         *)
(*                                                                           *)
(*   rh_resonance_lane_group q n      the group of the vectors of n residues *)
(*                                    modulo q, with lanewise addition       *)
(*   rh_resonance_lane_code n y       the code of a lane vector y            *)
(*   RH_RESONANCE_LANE_GROUP          it is an abelian group on the words    *)
(*   RH_RESONANCE_LANE_GROUP_FINITE   it is finite, of order q EXP n         *)
(*   RH_RESONANCE_LANE_CODE_IN        the code of a vector of residues is a  *)
(*                                    word                                   *)
(*   rh_resonance_setup_mirror_budget q p V n s J   the mirror budget        *)
(*   (pulse saturation is not a constant; it is the statement of the theorem *)
(*    RH_RESONANCE_PULSE_SATURATION of RH/rh_resonance_secant_proof.ml,      *)
(*    written with the constants of this file)                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A cold price over Z/q is a value function                               *)
(*   J:(real^2)layout->(idx->int)->real option with rh_cold_price            *)
(*   (integer_mod_ring q) J (a hypothesis); its center is rh_price_center    *)
(*   (integer_mod_ring q) J; the copy of f to the point s and the sup of     *)
(*   views are rh_view_copy D s f (D the carrier) and rh_view_sup; the       *)
(*   point (-1,1) is vector[-- &1; &1]; the cone integral and the aperture   *)
(*   mass are rh_resonance_cone_integral and rh_aperture_mass; the           *)
(*   logarithm of q is log(&q) (q prime).                                    *)
(* - The vectors of n residues modulo q (for a label e the lanes of b,       *)
(*   \j. rh_resonance_setup_b s j e, or of the output, \i. out i e) are      *)
(*   coded by the word codes of RH/rh_reflection_mirror_spec.ml:             *)
(*   rh_resonance_lane_code n y =                                            *)
(*   rh_reflection_mirror_word_code n (\i. num_of_int (y i)) for a lane      *)
(*   vector y:num->int of residues (only the lanes i < n matter). The        *)
(*   additive group of these vectors (lanewise addition modulo q) is         *)
(*   rh_resonance_lane_group q n on the format rh_reflection_mirror_words q  *)
(*   n (RH_RESONANCE_LANE_GROUP: for q nonzero an abelian group with that    *)
(*   carrier, with the lanewise operations). The same coding serves the      *)
(*   other reads with values in this group (for example rh_saturation of     *)
(*   RH/rh_comparison_saturation.ml).                                        *)
(* - The finite read cost is rh_cold_price_read_cost (integer_mod_ring q) J  *)
(*   g V x f with g the group of the values and x:idx->idx the coded         *)
(*   signal; the profile F scaled by tau is rh_profile_scale tau F, and that *)
(*   F is an aperture profile is rh_aperture_profile (rh_profile_fun F).     *)
(* - In RH_RESONANCE_PULSE_SATURATION: q is prime (prime q), the parameters  *)
(*   are p with rh_resonance_params q p, the carrier of V is FINITE and      *)
(*   nonempty, the setup is s with rh_resonance_setup (integer_mod_ring q) p *)
(*   V n s; the output is out.                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_resonance_circuit.ml";;
needs "RH/rh_angular_defs.ml";;
needs "RH/rh_resonance_secant_cone.ml";;
needs "RH/rh_comparison_aperture.ml";;
needs "RH/rh_read_cost.ml";;
needs "RH/rh_reflection_mirror_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lane vectors of residues as values of reads.                              *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_lane_group = new_definition
 `rh_resonance_lane_group (q:num) (n:num) =
    group(rh_reflection_mirror_words q n,
          rh_reflection_mirror_word_code n (\i. 0),
          (\w. rh_reflection_mirror_word_code n
                 (\i. (q - rh_reflection_mirror_word_of n w i) MOD q)),
          (\v w. rh_reflection_mirror_word_code n
                   (\i. (rh_reflection_mirror_word_of n v i +
                         rh_reflection_mirror_word_of n w i) MOD q)))`;;

let rh_resonance_lane_code = new_definition
 `rh_resonance_lane_code (n:num) (y:num->int) =
    rh_reflection_mirror_word_code n (\i. num_of_int (y i))`;;

let RH_RESONANCE_LANE_CODE_MEM = prove
 (`!q n (b:num->num).
        (!i. i < n ==> b i < q)
        ==> rh_reflection_mirror_word_code n b IN rh_reflection_mirror_words q n`,
  SMT_TAC[RH_REFLECTION_MIRROR_WORDS]);;

let RH_RESONANCE_LANE_WORD_EQ = prove
 (`!q n w (b:num->num).
        w IN rh_reflection_mirror_words q n
        ==> (rh_reflection_mirror_word_code n b = w <=>
             !i. i < n ==> b i = rh_reflection_mirror_word_of n w i)`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_WORDS; RH_REFLECTION_MIRROR_WORD_CODE_INJ]);;

let RH_RESONANCE_LANE_MOD_RADD = prove
 (`!a b q. (a + b MOD q) MOD q = (a + b) MOD q`,
  ASM_SMT_TAC[MOD_ADD_MOD; MOD_MOD_REFL]);;

let RH_RESONANCE_LANE_MOD_LADD = prove
 (`!a b q. (a MOD q + b) MOD q = (a + b) MOD q`,
  ASM_SMT_TAC[MOD_ADD_MOD; MOD_MOD_REFL]);;

let RH_RESONANCE_LANE_GROUP = prove
 (`!q n.
        ~(q = 0)
        ==> group_carrier (rh_resonance_lane_group q n) =
            rh_reflection_mirror_words q n /\
            abelian_group (rh_resonance_lane_group q n) /\
            group_id (rh_resonance_lane_group q n) =
            rh_reflection_mirror_word_code n (\i. 0) /\
            (!v w. v IN rh_reflection_mirror_words q n /\
                   w IN rh_reflection_mirror_words q n
                   ==> group_mul (rh_resonance_lane_group q n) v w =
                       rh_reflection_mirror_word_code n
                         (\i. (rh_reflection_mirror_word_of n v i +
                               rh_reflection_mirror_word_of n w i) MOD q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl rh_resonance_lane_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM rh_resonance_lane_group] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `!w. w IN rh_reflection_mirror_words q n
                      ==> !i. i < n ==> rh_reflection_mirror_word_of n w i < q`
    ASSUME_TAC THENL [SMT_TAC[RH_REFLECTION_MIRROR_WORDS]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RH_RESONANCE_LANE_CODE_MEM THEN
      ASM_SIMP_TAC[ARITH_RULE `~((q:num) = 0) ==> 0 < q`];
      ASM_SMT_TAC[RH_RESONANCE_LANE_CODE_MEM];
      ASM_SMT_TAC[RH_RESONANCE_LANE_CODE_MEM];
      ASM_SIMP_TAC[RH_REFLECTION_MIRROR_WORD_CODE_INJ;
        RH_REFLECTION_MIRROR_WORD_OF_CODE; RH_RESONANCE_LANE_MOD_RADD;
        RH_RESONANCE_LANE_MOD_LADD; ADD_ASSOC];
      ASM_SMT_TAC[RH_RESONANCE_LANE_WORD_EQ; RH_REFLECTION_MIRROR_WORD_OF_CODE;
        MOD_LT];
      ASM_SIMP_TAC[RH_REFLECTION_MIRROR_WORD_CODE_INJ;
        RH_REFLECTION_MIRROR_WORD_OF_CODE; RH_RESONANCE_LANE_MOD_LADD;
        RH_RESONANCE_LANE_MOD_RADD] THEN
      ASM_SMT_TAC[MOD_REFL]];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[group_carrier; group_id; group_mul; abelian_group;
      RH_REFLECTION_MIRROR_WORD_CODE_INJ] THEN MESON_TAC[ADD_SYM]]);;

let RH_RESONANCE_LANE_CODE_IN = prove
 (`!q n (y:num->int).
        (!i. i < n ==> &0 <= y i /\ y i < &q)
        ==> rh_resonance_lane_code n y IN rh_reflection_mirror_words q n`,
  ASM_SMT_TAC[rh_resonance_lane_code; RH_RESONANCE_LANE_CODE_MEM]);;

let RH_RESONANCE_LANE_GROUP_FINITE = prove
 (`!q n. ~(q = 0)
         ==> FINITE (group_carrier (rh_resonance_lane_group q n)) /\
             CARD (group_carrier (rh_resonance_lane_group q n)) = q EXP n`,
  SIMP_TAC[RH_RESONANCE_LANE_GROUP; RH_REFLECTION_MIRROR_WORDS]);;

(* ------------------------------------------------------------------------- *)
(* The mirror budget.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_setup_mirror_budget = new_definition
 `rh_resonance_setup_mirror_budget (q:num) (p:num#real) (V:(real^2)view)
     (n:num) (s:(int)rh_resonance_setup)
     (J:plane_price_int) <=>
    &n * (log(&q) * rh_resonance_cone_integral -
          inv(rh_resonance_params_b p pow 110)) <=
    rh_price_center (integer_mod_ring q) J
      (rh_view_sup V
         (rh_view_copy (rh_view_carrier V) (vector[-- &1; &1]:real^2)
            (\e. rh_resonance_lane_code n
                   (\j. rh_resonance_setup_b s j e)))) -
    rh_price_center (integer_mod_ring q) J V`;;
