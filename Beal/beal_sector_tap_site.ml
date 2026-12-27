(* ========================================================================= *)
(* The site of a sector tap.                                                 *)
(* For sectors J <= I with a common endpoint, a depth H >= 0 and a slope     *)
(* s > 0 there is a site p of the plane whose temperature is at least H on   *)
(* J, and whose positive part has a width on I that is at most H (1 + s D)   *)
(* and exceeds its width on J by at most H / s.                              *)
(*                                                                           *)
(*   BEAL_STAP_WIDTH_LE_ADD   the width on I of the positive part of p is    *)
(*                            at most its width on J plus H times the mass   *)
(*                            of a sector Q, if on I outside J the           *)
(*                            temperature of p is positive only in Q and     *)
(*                            is at most H                                   *)
(*   BEAL_STAP_BASE_LINE      for w > 0 and D a bound for the length of I,   *)
(*                            a point a of the plane whose temperature is    *)
(*                            >= 0 on J, <= D on I, <= 0 on I outside J,     *)
(*                            and there > -w only in a sector of length w    *)
(*   BEAL_STAP_EXISTS_SITE    the site                                       *)
(* The file has no definition.                                               *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_sector.ml, Beal/beal_cone_geometry.ml).  *)
(* - Sectors are si, sj (I, J above) and sq (Q) of the type beal_sector;     *)
(*   r in I is r IN beal_cone_sector_set si, J <= I is                       *)
(*   beal_cone_sector_le sj si, the endpoints, the mass and the width of f   *)
(*   are beal_cone_sector_lo si, _hi si, _mass si, _width si f.              *)
(* - The plane is real^2; the temperature of p at r is beal_cone_temp r p    *)
(*   (= p$1 * r + p$2).                                                      *)
(* - The positive part of the temperature is                                 *)
(*   \r. max (beal_cone_temp r p) (&0); it is continuous, so every width in  *)
(*   the file is a true integral (no junk value).                            *)
(* Inputs: Beal/beal_cone_geometry.ml (with Beal/beal_cone_sector.ml and the *)
(* measure library Beal/beal_lib_meas.ml that it needs).                     *)
(* Proofs. BEAL_STAP_WIDTH_LE_ADD by indicators on the whole line            *)
(* (BEAL_MEAS_INTEGRAL_RESTRICT, BEAL_MEAS_INTEGRAL_ADD,                     *)
(* BEAL_MEAS_INTEGRAL_MONO_AE, BEAL_CONE_SECTOR_INTEGRABLE_CONTINUOUS,       *)
(* BEAL_CONE_SECTOR_WIDTH_CONST); BEAL_STAP_BASE_LINE by the two explicit    *)
(* lines (BEAL_CONE_SECTOR_LE_IFF, _MK, _MEM_IFF); BEAL_STAP_EXISTS_SITE     *)
(* from them with p = H % (beal_cone_up (&1) + s % a)                        *)
(* (BEAL_CONE_TEMP_SMUL, _ADD, _UP, BEAL_CONE_SECTOR_WIDTH_MONO,             *)
(* _WIDTH_CONST, _MASS_LE_ONE, _MASS_LE_SUB, BEAL_CONE_CONTINUOUS_TEMP).     *)
(* The proof of BEAL_STAP_EXISTS_SITE rests, through                         *)
(* BEAL_CONE_SECTOR_MASS_LE_ONE of Beal/beal_cone_geometry.ml, on            *)
(* BEAL_CONE_SLOPE_VOL_GAUSSIAN of Beal/beal_cone_support_gaussian.ml.       *)
(* Used in Beal/beal_sector_tap_casting.ml (BEAL_STAP_EXISTS_SITE, in        *)
(* BEAL_STAP_EXISTS_ONE: the site of the fresh tap, with s = exp (l / 2)).   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_STAP_WIDTH_LE_ADD = prove
 (`!si sj sq H (p:real^2).
        &0 <= H /\
        (!r. r IN beal_cone_sector_set si /\
             ~(r IN beal_cone_sector_set sj) /\
             &0 < beal_cone_temp r p
             ==> r IN beal_cone_sector_set sq /\ beal_cone_temp r p <= H)
        ==> beal_cone_sector_width si (\r. max (beal_cone_temp r p) (&0)) <=
            beal_cone_sector_width sj (\r. max (beal_cone_temp r p) (&0)) +
            beal_cone_sector_mass sq * H`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\r. max (beal_cone_temp r p) (&0)) real_continuous_on (:real)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_MAX THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; BEAL_CONE_CONTINUOUS_TEMP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN beal_cone_sector_set si /\ ~(r IN beal_cone_sector_set sj)
        ==> (\r. max (beal_cone_temp r p) (&0)) r <= H /\
            ((\r. max (beal_cone_temp r p) (&0)) r = &0 \/
             r IN beal_cone_sector_set sq)`
  MP_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!r. &0 <= (\r. max (beal_cone_temp r p) (&0)) r`
  MP_TAC THENL [GEN_TAC THEN BETA_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`\r. max (beal_cone_temp r p) (&0)`,`f:real->real`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[GSYM BEAL_CONE_SECTOR_WIDTH_CONST; beal_cone_sector_width;
    BEAL_CONE_SLOPE_INTEGRAL_MEAS] THEN
  MAP_EVERY (fun (s,g) ->
    MP_TAC(ISPECL [`beal_cone_slope_density`; s; `(:real)`; g]
      BEAL_MEAS_INTEGRAL_RESTRICT))
   [`beal_cone_sector_set sq`,`\r:real. (H:real)`;
    `beal_cone_sector_set sj`,`f:real->real`;
    `beal_cone_sector_set si`,`f:real->real`] THEN
  ASM_SIMP_TAC[INTER_UNIV; GSYM BEAL_CONE_SLOPE_INTEGRABLE_MEAS;
    BEAL_CONE_SECTOR_INTEGRABLE_CONTINUOUS; REAL_CONTINUOUS_ON_CONST] THEN
  REWRITE_TAC[BEAL_CONE_SLOPE_INTEGRABLE_MEAS] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  ASM_SIMP_TAC[GSYM BEAL_MEAS_INTEGRAL_ADD] THEN
  MATCH_MP_TAC BEAL_MEAS_INTEGRAL_MONO_AE THEN
  ASM_SIMP_TAC[BEAL_CONE_SLOPE_VOL_MEAS; BEAL_MEAS_INTEGRABLE_ADD] THEN
  ASM_SMT_TAC[BEAL_MEAS_AE_OF_FORALL]);;

let BEAL_STAP_BASE_LINE = prove
 (`!si sj D w.
        beal_cone_sector_le sj si /\
        (beal_cone_sector_lo sj = beal_cone_sector_lo si \/
         beal_cone_sector_hi sj = beal_cone_sector_hi si) /\
        beal_cone_sector_hi si - beal_cone_sector_lo si <= D /\
        &0 < w
        ==> ?(a:real^2) sq.
                beal_cone_sector_hi sq - beal_cone_sector_lo sq = w /\
                (!r. r IN beal_cone_sector_set sj
                     ==> &0 <= beal_cone_temp r a) /\
                (!r. r IN beal_cone_sector_set si
                     ==> beal_cone_temp r a <= D) /\
                (!r. r IN beal_cone_sector_set si /\
                     ~(r IN beal_cone_sector_set sj) /\
                     --w < beal_cone_temp r a
                     ==> r IN beal_cone_sector_set sq /\
                         beal_cone_temp r a <= &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_CONE_SECTOR_LE_IFF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  ASSUME_TAC(SPEC `sj:beal_sector` BEAL_CONE_SECTOR_LT) THEN
  STRIP_TAC THENL
   [EXISTS_TAC `vector[-- &1; beal_cone_sector_hi sj]:real^2` THEN
    EXISTS_TAC `beal_cone_sector_mk (beal_cone_sector_hi sj)
                                    (beal_cone_sector_hi sj + w)` THEN
    MP_TAC(SPECL [`beal_cone_sector_hi sj`; `beal_cone_sector_hi sj + w`]
      BEAL_CONE_SECTOR_MK);
    EXISTS_TAC `vector[&1; --(beal_cone_sector_lo sj)]:real^2` THEN
    EXISTS_TAC `beal_cone_sector_mk (beal_cone_sector_lo sj - w)
                                    (beal_cone_sector_lo sj)` THEN
    MP_TAC(SPECL [`beal_cone_sector_lo sj - w`; `beal_cone_sector_lo sj`]
      BEAL_CONE_SECTOR_MK)] THEN
  (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
   ASM_REWRITE_TAC[BEAL_CONE_SECTOR_MEM_IFF; beal_cone_temp; VECTOR_2] THEN
   REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC));;

let BEAL_STAP_EXISTS_SITE = prove
 (`!si sj H s D.
        beal_cone_sector_le sj si /\
        (beal_cone_sector_lo sj = beal_cone_sector_lo si \/
         beal_cone_sector_hi sj = beal_cone_sector_hi si) /\
        beal_cone_sector_hi si - beal_cone_sector_lo si <= D /\
        &0 <= H /\ &0 < s
        ==> ?p:real^2.
                (!r. r IN beal_cone_sector_set sj
                     ==> H <= beal_cone_temp r p) /\
                beal_cone_sector_width si
                  (\r. max (beal_cone_temp r p) (&0)) <=
                H * (&1 + s * D) /\
                beal_cone_sector_width si
                  (\r. max (beal_cone_temp r p) (&0)) <=
                beal_cone_sector_width sj
                  (\r. max (beal_cone_temp r p) (&0)) + H * inv s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`si:beal_sector`; `sj:beal_sector`; `D:real`; `inv s`]
    BEAL_STAP_BASE_LINE) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real^2`
   (X_CHOOSE_THEN `sq:beal_sector` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `p:real^2 = H % (beal_cone_up(&1) + s % a)` THEN
  SUBGOAL_THEN
   `!r. beal_cone_temp r p = H * (&1 + s * beal_cone_temp r a)`
  ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    REWRITE_TAC[BEAL_CONE_TEMP_SMUL; BEAL_CONE_TEMP_ADD; BEAL_CONE_TEMP_UP];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < D` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL BEAL_CONE_SECTOR_LT) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `p:real^2` THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
     GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
     ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    SUBGOAL_THEN `&0 <= H * (&1 + s * D)` ASSUME_TAC THENL
      [ASM_SMT_TAC[REAL_LE_MUL];
       ALL_TAC] THEN
     TRANS_TAC REAL_LE_TRANS
      `beal_cone_sector_width si (\r:real. H * (&1 + s * D))` THEN
     CONJ_TAC THENL
      [MATCH_MP_TAC BEAL_CONE_SECTOR_WIDTH_MONO THEN
       REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN CONJ_TAC THENL
        [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_LADD; REAL_LT_IMP_LE];
         MATCH_MP_TAC REAL_CONTINUOUS_ON_MAX THEN
         REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; BEAL_CONE_CONTINUOUS_TEMP]];
       REWRITE_TAC[BEAL_CONE_SECTOR_WIDTH_CONST] THEN
       GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
       ASM_SIMP_TAC[REAL_LE_RMUL; BEAL_CONE_SECTOR_MASS_LE_ONE]];
    TRANS_TAC REAL_LE_TRANS
      `beal_cone_sector_width sj (\r. max (beal_cone_temp r p) (&0)) +
       beal_cone_sector_mass sq * H` THEN
     CONJ_TAC THENL
      [MATCH_MP_TAC BEAL_STAP_WIDTH_LE_ADD THEN
       CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
       X_GEN_TAC `r:real` THEN
       DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
       ASM_REWRITE_TAC[REAL_MUL_POS_LT] THEN
       DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
        [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
       FIRST_X_ASSUM(MP_TAC o SPEC `r:real` o check (fun th ->
         free_in `sq:beal_sector` (concl th) && is_forall (concl th))) THEN
       ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
        [ASM_SIMP_TAC[REAL_ARITH `--inv s = (-- &1) / s`; REAL_LT_LDIV_EQ] THEN
         ASM_REAL_ARITH_TAC;
         ALL_TAC] THEN
       STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
       GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
       MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
       MATCH_MP_TAC(REAL_ARITH `&0 <= s * --t ==> &1 + s * t <= &1`) THEN
       MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
       ASM_SMT_TAC[REAL_LE_LADD; REAL_LE_LMUL;
         BEAL_CONE_SECTOR_MASS_LE_SUB]]]);;

type_invention_error := false;;
