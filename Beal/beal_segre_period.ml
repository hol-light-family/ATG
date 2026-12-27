(* ========================================================================= *)
(* For an angle g, a period q >= 2, an energy bound k > 0 and a height       *)
(* t >= 0 there are an input band E of logarithmic length log q that covers  *)
(* the frequencies up to powers of q and an output band D of length at       *)
(* least (1 - 6 eta) log q such that the rectangular profile of height t on  *)
(* D has energy at most k and is supplied, in the wide middle sector, by     *)
(* the profile of height 3 t on E on one side and nothing on the other.      *)
(*                                                                           *)
(*   BEAL_SEGRE_LENGTH_LOSS        the loss of length:                       *)
(*                                 log ((1 + eta) / (1 - eta)) <=            *)
(*                                 6 eta log q                               *)
(*   BEAL_SEGRE_PERIODS            the bands D and E exist                   *)
(* No definition.                                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The angle is g:beal_angle (a type: no validity hypothesis); eta is      *)
(*   beal_angle_eta g, the two sides are beal_angle_side g b (b:bool) and    *)
(*   beal_angle_side g (~b), the wide middle sector is beal_angle_wide g.    *)
(* - The bands D, E are bd, be:beal_band; that E covers is                   *)
(*   beal_prof_covers q (beal_band_set be); the length of E is               *)
(*   beal_band_len be; the rectangular profile of height t on D is           *)
(*   beal_band_up bd (&0) t; nothing is \r. &0.                              *)
(* - log: every argument is positive under the hypotheses                    *)
(*   ((1 + eta) / (1 - eta) with 0 < eta <= 1/10 by BEAL_ANGLE_POS and       *)
(*   BEAL_ANGLE_SMALL; q >= 2).                                              *)
(* - The term beal_band_up bd (&0) t r - &0 is kept as written (it is the    *)
(*   shape r * (f r - a) <= kappa log p of the hypothesis of the window      *)
(*   laws, at the floor a = 0).                                              *)
(* Inputs: Beal/beal_angle.ml (the type beal_angle, its components,          *)
(* BEAL_ANGLE_RADII_WIDE); Beal/beal_profile_covers.ml (beal_prof_covers,    *)
(* BEAL_BAND_COVERS) and through it Beal/beal_profile_band.ml                *)
(* (beal_band_up, BEAL_BAND_UP_OF_MEM, _UP_OF_NOT_MEM) and                   *)
(* Beal/beal_band.ml (beal_band, beal_band_mk, beal_band_len);               *)
(* Beal/beal_profile_energy.ml (beal_prof_energy_le).                        *)
(* Used in Beal/beal_segre_thermal.ml (BEAL_SEGRE_PERIODS).                  *)
(* The proof of BEAL_SEGRE_PERIODS takes, with c = (1 - eta) / 2,            *)
(* d = (1 + eta) / 2 and a = k / (t + 1), the bands E = [d a / q, d a) and   *)
(* D = [(d a / q) / c, a).                                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_angle.ml";;
needs "Beal/beal_profile_covers.ml";;
needs "Beal/beal_profile_energy.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_SEGRE_LENGTH_LOSS = prove
 (`!g q. &2 <= q
         ==> log ((&1 + beal_angle_eta g) / (&1 - beal_angle_eta g)) <=
             &6 * beal_angle_eta g * log q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_ANGLE_POS) THEN
  MP_TAC(SPEC_ALL BEAL_ANGLE_SMALL) THEN
  SPEC_TAC(`beal_angle_eta g`,`eta:real`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&1 / &2 <= log q` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&2)` THEN
   ASM_SMT_TAC[LOG2_APPROX_32; LOG_MONO_LE_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 - eta` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `eta * eta <= eta * &1 / &10` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&3 * eta` THEN CONJ_TAC THENL
   [MP_TAC(SPEC `(&1 + eta) / (&1 - eta) - &1` LOG_LE) THEN
    REWRITE_TAC[REAL_ARITH `&1 + (x - &1) = x`] THEN
    SUBGOAL_THEN
     `&1 <= (&1 + eta) / (&1 - eta) /\
      (&1 + eta) / (&1 - eta) <= &1 + &3 * eta`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    SUBGOAL_THEN `&6 * eta * &1 / &2 <= &6 * eta * log q` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      REAL_ARITH_TAC]]);;

let BEAL_SEGRE_PERIODS = prove
 (`!g q k t.
        &2 <= q /\ &0 < k /\ &0 <= t
        ==> ?bd be.
                beal_prof_covers q (beal_band_set be) /\
                beal_band_len be = log q /\
                (&1 - &6 * beal_angle_eta g) * log q <= beal_band_len bd /\
                (!r. &0 < r ==> r * (beal_band_up bd (&0) t r - &0) <= k) /\
                (!b. beal_prof_energy_le
                       (beal_angle_side g b) (beal_angle_side g (~b))
                       (beal_angle_wide g)
                       (beal_band_up be (&0) (&3 * t)) (\r. &0)
                       (beal_band_up bd (&0) t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_ANGLE_POS) THEN
  MP_TAC(SPEC_ALL BEAL_ANGLE_SMALL) THEN
  MP_TAC(SPEC_ALL BEAL_SEGRE_LENGTH_LOSS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `g:beal_angle` BEAL_ANGLE_RADII_WIDE) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  SPEC_TAC(`beal_angle_eta g`,`eta:real`) THEN GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "rad") THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `&1 / &3 <= (&1 - eta) / &2 /\ &0 < (&1 - eta) / &2 /\
    &0 < (&1 + eta) / &2 /\ (&1 + eta) / &2 < (&1 - eta) / &2 * &2 /\
    ((&1 + eta) / &2) / ((&1 - eta) / &2) = (&1 + eta) / (&1 - eta)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    SUBGOAL_THEN `&0 < &1 - eta` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  REMOVE_THEN "rad" MP_TAC THEN
  ABBREV_TAC `c = (&1 - eta) / &2` THEN ABBREV_TAC `d = (&1 + eta) / &2` THEN
  DISCH_THEN(LABEL_TAC "rad") THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < q /\ &1 < q /\ &0 < t + &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `d < c * q` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LTE_TRANS; REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < k / (t + &1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `!r. r < k / (t + &1) <=> r * (t + &1) < k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ]; ALL_TAC] THEN
  ABBREV_TAC `a = k / (t + &1)` THEN
  ABBREV_TAC `e1 = d * a / q` THEN
  SUBGOAL_THEN `&0 < e1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `e1 * q = d * a` ASSUME_TAC THENL
   [EXPAND_TAC "e1" THEN UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `e1 < d * a` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `e1 * q`)) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `e1 < a * c` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_RCANCEL_IMP THEN EXISTS_TAC `q:real` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a * c) * q = (c * q) * a` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < e1 / c /\ e1 / c < a` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `!r. e1 / c <= r <=> e1 <= r * c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`beal_band_mk (e1 / c) a`; `beal_band_mk e1 (d * a)`] THEN
  MP_TAC(SPECL [`e1:real`; `d * a`] BEAL_BAND_MK) THEN
  MP_TAC(SPECL [`e1 / c`; `a:real`] BEAL_BAND_MK) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC BEAL_BAND_COVERS THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[beal_band_len; REAL_EQ_LDIV_EQ];
    ASM_REWRITE_TAC[beal_band_len] THEN
    SUBGOAL_THEN `a / (e1 / c) = q / (d / c)` SUBST1_TAC THENL
     [UNDISCH_TAC `e1 * q = d * a` THEN
      MAP_EVERY UNDISCH_TAC
       [`&0 < e1`; `&0 < c`; `&0 < d`; `&0 < q`; `&0 < a`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[LOG_DIV; REAL_LT_DIV];
    REWRITE_TAC[REAL_SUB_RZERO] THEN
    ASM_CASES_TAC `r IN beal_band_set (beal_band_mk (e1 / c) a)` THEN
    ASM_SIMP_TAC[BEAL_BAND_UP_OF_MEM; BEAL_BAND_UP_OF_NOT_MEM;
                 REAL_MUL_RZERO; REAL_LT_IMP_LE] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BEAL_BAND_MEM_IFF]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= t ==> max (&0) t = t`] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[beal_prof_energy_le; REAL_MUL_RZERO; REAL_ADD_RID] THEN
  SUBGOAL_THEN
   `!r1. &0 <= beal_band_up (beal_band_mk e1 (d * a)) (&0) (&3 * t) r1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_BAND_UP_OF_MEM; BEAL_BAND_UP_OF_NOT_MEM];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `r IN beal_band_set (beal_band_mk (e1 / c) a)` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[BEAL_BAND_UP_OF_NOT_MEM; REAL_MUL_RZERO; REAL_LE_MUL]] THEN
  SUBGOAL_THEN `c * r <= r1 /\ r1 <= d * r` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_angle_side];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BEAL_BAND_MEM_IFF]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `r1 IN beal_band_set (beal_band_mk e1 (d * a))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_BAND_MEM_IFF; REAL_LET_TRANS; REAL_LT_LMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_BAND_UP_OF_MEM;
               REAL_ARITH `&0 <= t ==> max (&0) t = t /\
                                       max (&0) (&3 * t) = &3 * t`] THEN
  SUBGOAL_THEN `&1 / &3 * r <= c * r` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `r * t <= (&3 * r1) * t` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

type_invention_error := false;;
