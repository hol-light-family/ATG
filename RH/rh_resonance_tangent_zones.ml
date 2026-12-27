(* ========================================================================= *)
(* More estimates on tangent zones. Momenta within zones satisfy the         *)
(* fraction tolerance; the weaker pin error bound keeps a summand in its     *)
(* wider strip; at contact points in the target the precision margin         *)
(* covers the boost.                                                         *)
(*                                                                           *)
(* Encoding (RH/rh_resonance_tangent_locate.ml,                              *)
(* RH/rh_resonance_tangent_target.ml, RH/rh_resonance_tangent_defs.ml).      *)
(* Pulse parameters p:num#real with rh_resonance_params q p; a tangent is a  *)
(* triple l:real#real#real with                                              *)
(* rh_resonance_tangent q p (rh_resonance_params_psi q p) l; its zones,      *)
(* strips and affine comparison bounds are                                   *)
(* rh_resonance_tangent_zone p l i, _strip p l i, _aff p l i, and its        *)
(* coefficients are rh_resonance_tangent_a l, _c l; the target and psi are   *)
(* rh_resonance_params_boost_region q p and rh_resonance_params_psi q p;     *)
(* the parameters k, B, U, chi, sigma, zeta are                              *)
(* &(rh_resonance_params_k p), rh_resonance_params_b, _u, _chi, _sigma,      *)
(* _zeta; the slope is rh_resonance_slope; the coordinates of a momentum P   *)
(* are P$1, P$2; a scalar multiple of P is r % P.                            *)
(*  - The contact points of l and the unscaled aspiration are                *)
(*    rh_resonance_tangent_contact q p l (a set of momenta) and              *)
(*    rh_resonance_tangent_goal q p P. A finite set of tangents is a FINITE  *)
(*    set of triples, each a tangent.                                        *)
(* The theorems assume rh_resonance_params q p and that l is a tangent.      *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_locate.ml";;
needs "RH/rh_resonance_tangent_target.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Zones: position, size, slope, fraction test, strips.                      *)
(* ------------------------------------------------------------------------- *)

let RH_RESONANCE_TANGENT_ZONE_POS = prove
 (`!q p (l:real#real#real) i (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ P IN rh_resonance_tangent_zone p l i
        ==> &0 < P$1`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_ZONE_ONE]);;

let RH_RESONANCE_TANGENT_ZONE_UPPER = prove
 (`!q p (l:real#real#real) i (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ i <= rh_resonance_params_k p /\
        P IN rh_resonance_tangent_zone p l i
        ==> P$1 <= rh_resonance_params_b p pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_ZONE_BAND) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &i` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(P:real^2)$1 <= &q * &i` ASSUME_TAC THENL
   [UNDISCH_TAC `(P:real^2)$1 / &i <= &q` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&i <= rh_resonance_params_b p` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&q * &i <= &q * rh_resonance_params_b p` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&q * rh_resonance_params_b p <= rh_resonance_params_b p pow 2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL; RH_RESONANCE_PARAMS_Q_LE];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_ZONES_POW_LEMMA = prove
 (`!q p. rh_resonance_params q p
         ==> &3 * rh_resonance_params_t p <= rh_resonance_params_u p /\
             &2 * rh_resonance_params_w0 p <= rh_resonance_params_chi p /\
             &2 * inv(rh_resonance_params_b p pow 8) +
             &2 * rh_resonance_params_w0 p <=
             inv(rh_resonance_params_b p pow 3) /\
             &4 * inv(rh_resonance_params_b p pow 43) <=
             rh_resonance_params_zeta p /\
             rh_resonance_params_sigma p * rh_resonance_params_b p pow 2 =
             inv(rh_resonance_params_b p pow 43) /\
             rh_resonance_params_kappa p * rh_resonance_params_t p =
             rh_resonance_params_sigma p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS) THEN
  REWRITE_TAC[rh_resonance_params_w0; rh_resonance_params_chi;
              rh_resonance_params_zeta; rh_resonance_params_kappa;
              rh_resonance_params_sigma; rh_resonance_params_t;
              rh_resonance_params_u] THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_RESONANCE_TANGENT_LOCATE_GROW THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC RH_RESONANCE_TANGENT_LOCATE_GROW_INV THEN
    ASM_SMT_TAC[];
    MP_TAC(SPECL [`B:real`; `&4`; `3`; `8`]
           RH_RESONANCE_TANGENT_LOCATE_GROW_INV) THEN
    MP_TAC(SPECL [`B:real`; `&1`; `8`; `15`]
           RH_RESONANCE_TANGENT_LOCATE_GROW_INV) THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC RH_RESONANCE_TANGENT_LOCATE_GROW_INV THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[RH_RESONANCE_TANGENT_LOCATE_POW_DIV_INV];
    ASM_SMT_TAC[real_div; REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_POW_NZ;
                REAL_MUL_RID]]);;

let RH_RESONANCE_TANGENT_ZONE_SLOPE = prove
 (`!q p (l:real#real#real) i (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ P IN rh_resonance_tangent_zone p l i
        ==> abs(rh_resonance_slope P) < rh_resonance_params_u p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_ZONE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_ZONES_POW_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_PARAMS_T_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `(P:real^2) IN rh_resonance_tangent_zone p l i` THEN
  REWRITE_TAC[rh_resonance_tangent_zone; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[rh_resonance_slope; REAL_ABS_DIV;
    REAL_ARITH `&0 < x ==> abs x = x`; REAL_LT_LDIV_EQ] THEN
  SUBGOAL_THEN
   `(&2 * rh_resonance_params_t p) * (P:real^2)$1 <
    rh_resonance_params_u p * P$1`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_ZONE_RATIO = prove
 (`!q p (l:real#real#real) i (P:real^2) (Q:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        1 <= i /\ P IN rh_resonance_tangent_zone p l i /\
        Q IN rh_resonance_tangent_zone p l 1
        ==> abs(Q$1 / P$1 - &1 / &i) <= rh_resonance_params_chi p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_ZONE_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_ZONES_POW_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &i` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(Q:real^2) IN rh_resonance_tangent_zone p l 1` THEN
  UNDISCH_TAC `(P:real^2) IN rh_resonance_tangent_zone p l i` THEN
  REWRITE_TAC[rh_resonance_tangent_zone; IN_ELIM_THM; rh_resonance_tangent_dev;
              REAL_DIV_1] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(Q:real^2)$1 / (P:real^2)$1 - &1 / &i = (Q$1 - P$1 / &i) / P$1`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~((P:real^2)$1 = &0) /\ ~(&i = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (P:real^2)$1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`;
    REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN
   `rh_resonance_params_chi p * &1 <=
    rh_resonance_params_chi p * (P:real^2)$1`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_TANGENT_STRIP_OF_PIN = prove
 (`!q p (l:real#real#real) i j (P:real^2) (Q:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        P IN rh_resonance_tangent_zone p l i /\
        abs(Q$1 / &j - P$1 / &i) <= inv(rh_resonance_params_b p pow 8)
        ==> Q IN rh_resonance_tangent_strip p l j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_ZONES_POW_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(P:real^2) IN rh_resonance_tangent_zone p l i` THEN
  REWRITE_TAC[rh_resonance_tangent_zone; rh_resonance_tangent_strip;
              IN_ELIM_THM; rh_resonance_tangent_dev] THEN
  STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Contact points in the target.                                             *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_contact = new_definition
 `rh_resonance_tangent_contact (q:num) (p:num#real) (l:real#real#real) =
    {P:real^2 |
       P IN rh_resonance_params_boost_region q p /\
       rh_resonance_tangent_a l * (P$1 / &(rh_resonance_params_k p)) +
       rh_resonance_tangent_c l =
       rh_resonance_params_psi q p (P$1 / &(rh_resonance_params_k p))}`;;

let RH_RESONANCE_TANGENT_COVER = prove
 (`!q p.
        rh_resonance_params q p
        ==> ?S. FINITE S /\
                (!l. l IN S
                     ==> rh_resonance_tangent q p (rh_resonance_params_psi q p)
                           l) /\
                !P. P IN rh_resonance_params_boost_region q p
                    ==> ?l. l IN S /\ P IN rh_resonance_tangent_contact q p l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_RESONANCE_PARAMS_PSI_COVER) THEN
  REWRITE_TAC[rh_resonance_tangent_cover] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(real#real#real)->bool` STRIP_ASSUME_TAC o
             CONJUNCT2) THEN
  EXISTS_TAC `S:(real#real#real)->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:real^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(P:real^2)$1 / &(rh_resonance_params_k p)`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(P:real^2) IN rh_resonance_params_boost_region q p` THEN
    SIMP_TAC[rh_resonance_params_boost_region; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:real#real#real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[rh_resonance_tangent_contact; IN_ELIM_THM]);;

let RH_RESONANCE_TANGENT_CONTACT_ZONE = prove
 (`!q p (l:real#real#real).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l
        ==> rh_resonance_tangent_contact q p l SUBSET
            rh_resonance_tangent_zone p l (rh_resonance_params_k p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; rh_resonance_tangent_contact;
              rh_resonance_params_boost_region; IN_ELIM_THM;
              IN_REAL_INTERVAL] THEN
  X_GEN_TAC `P:real^2` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_ZONES_POW_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_LOCATE_TANGENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < rh_resonance_params_eta p /\ &0 < rh_resonance_params_zeta p /\
    &0 < rh_resonance_params_t p`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PARAMS_ETA_POS; RH_RESONANCE_PARAMS_ZETA_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= (P:real^2)$1` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_HZ_ONE; RH_RESONANCE_PARAMS_K_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (P:real^2)$1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_tangent_zone; IN_ELIM_THM;
              rh_resonance_tangent_dev] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[rh_resonance_slope; REAL_LE_RDIV_EQ];
    UNDISCH_TAC `rh_resonance_slope P <= rh_resonance_params_t p` THEN
    ASM_SIMP_TAC[rh_resonance_slope; REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN
     `rh_resonance_params_t p * (P:real^2)$1 <
      rh_resonance_params_u p * P$1`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC]);;

let RH_RESONANCE_TANGENT_CONTACT_STRIP_UNIT = prove
 (`!q p (l:real#real#real) (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        P IN rh_resonance_tangent_contact q p l
        ==> inv(&(rh_resonance_params_k p)) % P IN
            rh_resonance_tangent_strip p l 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_CONTACT_ZONE) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `P:real^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `l:real#real#real`;
                `rh_resonance_params_k p`] RH_RESONANCE_TANGENT_ZONE_STRIP) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `P:real^2`) THEN
  ASM_REWRITE_TAC[rh_resonance_tangent_strip; IN_ELIM_THM;
    rh_resonance_tangent_dev; VECTOR_MUL_COMPONENT; REAL_DIV_1; real_div;
    REAL_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The unscaled aspiration on the target.                                    *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_tangent_goal = new_definition
 `rh_resonance_tangent_goal (q:num) (p:num#real) (P:real^2) =
    ((&1 + rh_resonance_params_sigma p) * &(rh_resonance_params_k p)) *
    rh_resonance_params_psi q p (P$1 / &(rh_resonance_params_k p))`;;

let RH_RESONANCE_TANGENT_GOAL_BOUND = prove
 (`!q p (l:real#real#real) (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        P IN rh_resonance_tangent_contact q p l
        ==> rh_resonance_tangent_goal q p P <=
            rh_resonance_tangent_aff p l (rh_resonance_params_k p) P +
            rh_resonance_params_zeta p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= rh_resonance_params_k p` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PARAMS_K_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_CONTACT_ZONE) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `P:real^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `p:num#real`; `l:real#real#real`;
                `rh_resonance_params_k p`; `P:real^2`]
               RH_RESONANCE_TANGENT_ZONE_UPPER) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rh_resonance_params_psi q p
      ((P:real^2)$1 / &(rh_resonance_params_k p)) <= &q`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_TANGENT_ZONE_BAND; RH_RESONANCE_PARAMS_PSI_COVER;
     rh_resonance_tangent_cover];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_TANGENT_ZONES_POW_LEMMA) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < rh_resonance_params_sigma p /\ &0 < rh_resonance_params_kappa p /\
    &0 < rh_resonance_params_b p /\ &q <= rh_resonance_params_b p /\
    &(rh_resonance_params_k p) <= rh_resonance_params_b p`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_PARAMS_SIGMA_POS; RH_RESONANCE_PARAMS_KAPPA_POS;
                  RH_RESONANCE_GEOMETRY_TACTIC_BOUNDS];
    ALL_TAC] THEN
  UNDISCH_TAC `(P:real^2) IN rh_resonance_tangent_contact q p l` THEN
  REWRITE_TAC[rh_resonance_tangent_contact; rh_resonance_params_boost_region;
              IN_ELIM_THM; IN_REAL_INTERVAL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:real^2)$2 <= rh_resonance_params_t p * P$1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_resonance_slope; REAL_LE_LDIV_EQ;
                RH_RESONANCE_TANGENT_ZONE_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_RESONANCE_TANGENT_SLOPE_DECOMP; rh_resonance_tangent_goal] THEN
  ABBREV_TAC
   `y = rh_resonance_params_psi q p
          ((P:real^2)$1 / &(rh_resonance_params_k p))` THEN
  ABBREV_TAC `k = &(rh_resonance_params_k p)` THEN
  ABBREV_TAC `sg = rh_resonance_params_sigma p` THEN
  ABBREV_TAC `kp = rh_resonance_params_kappa p` THEN
  ABBREV_TAC `tt = rh_resonance_params_t p` THEN
  ABBREV_TAC `bb = rh_resonance_params_b p` THEN
  SUBGOAL_THEN `(sg * k) * y <= (sg * k) * &q` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `sg * k * &q <= sg * bb pow 2` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_2; REAL_LE_MUL2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `kp * (&2 * tt * (P:real^2)$1 + P$2) <= kp * (&3 * tt * P$1)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

let RH_RESONANCE_TANGENT_GOAL_SMALL = prove
 (`!q p (l:real#real#real) (P:real^2).
        rh_resonance_params q p /\
        rh_resonance_tangent q p (rh_resonance_params_psi q p) l /\
        P IN rh_resonance_tangent_contact q p l
        ==> rh_resonance_tangent_goal q p P <= rh_resonance_params_b p pow 4`,
  ASM_SMT_TAC[RH_RESONANCE_TANGENT_GOAL_BOUND;
    RH_RESONANCE_TANGENT_ZONE_PAID; RH_RESONANCE_PARAMS_K_POS;
    RH_RESONANCE_TANGENT_CONTACT_ZONE]);;
