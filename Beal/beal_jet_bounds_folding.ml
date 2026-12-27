(* ========================================================================= *)
(* Folding a band into the fundamental period [lo, p * lo) by the frequency  *)
(* shifts r -> p^m * r. A fold of a band is a finite partition of the        *)
(* period into bands, each with the finite set of the shifts that carry it   *)
(* into the band; the shifted parts (tiles) partition the band, so that      *)
(* integrals against the logarithmic Haar measure, lengths, widths and the   *)
(* integral psi of a flag are sums over the tiles.                           *)
(*                                                                           *)
(*   beal_jets_factor p m : real        the frequency shift factor p^m       *)
(*   beal_jets_tile p D m : beal_band   the band D shifted by the factor p^m *)
(*   beal_jets_base p bi : beal_band    the fundamental period of the band,  *)
(*                                      from lo to p * lo (BEAL_JETS_BASE:   *)
(*                                      its ends)                            *)
(*   ff:beal_fold                       a fold, the pair (parts,shifts) of   *)
(*                                      type (beal_band->bool)#              *)
(*                                      (beal_band->num->bool), with         *)
(*                                      beal_jets_fold p bi ff               *)
(*   beal_jets_fold_parts ff, beal_jets_fold_shifts ff D                     *)
(*                                      its two components                   *)
(*                                      (BEAL_JETS_FOLD_CLAUSES: on an       *)
(*                                      explicit pair)                       *)
(*   beal_jets_density fl u : real      the integrand of psi                 *)
(* Theorems: BEAL_JETS_FACTOR_POS; BEAL_JETS_FOLD_FINITE_PARTS,              *)
(* _FINITE_SHIFTS, _SUB, _COVER, _DISJOINT, _IFF_MEM (the six conjuncts of   *)
(* beal_jets_fold); BEAL_JETS_FOLD_SMALL, _EXISTS_FOLD, _TILE_LE,            *)
(* _TILE_COVER, _TILE_UNIQUE, _SUM_INTEGRAL, _SUM_LEN, _SUM_LEN_P,           *)
(* _SUM_WIDTH; BEAL_JETS_FOLD_SUM_PSI, BEAL_JETS_PSI_SCALE.                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The prime is p:num with the hypothesis prime p in every statement that  *)
(*   mentions p (the definitions do not contain it). The band is bi (I is a  *)
(*   HOL constant), the fold is ff, the flag is fl.                          *)
(* - Bands are the type beal_band of Beal/beal_band.ml: r in D is            *)
(*   r IN beal_band_set D, the inclusion of bands is beal_band_le D D', the  *)
(*   scaled band is beal_band_scale D c (meaningful for &0 < c).             *)
(*   beal_jets_tile p D m is beal_band_scale D (beal_jets_factor p m);       *)
(*   beal_jets_base p bi is beal_jets_strip_period p (beal_band_lo bi) of    *)
(*   Beal/beal_jet_bounds_strip.ml, the band from lo to p * lo.              *)
(* - A fold is a pair with the validity predicate beal_jets_fold p bi ff.    *)
(*   Its conjuncts: parts is finite; shifts D is finite for EVERY band D;    *)
(*   the parts lie in the period and cover it; they are pairwise disjoint    *)
(*   (pairwise with DISJOINT of the sets of the bands); the shifts of a      *)
(*   part are the m that carry its points into the band. That a fold exists  *)
(*   is ?ff. beal_jets_fold p bi ff. Sums over the parts and the shifts are  *)
(*   sum; the number of the shifts of D is CARD.                             *)
(* - Integrals against the logarithmic Haar measure: f integrable on D is    *)
(*   beal_meas_integrable_on beal_prof_log_haar (beal_band_set D) f, the     *)
(*   integral over D is beal_meas_integral_on beal_prof_log_haar             *)
(*   (beal_band_set D) f (0 if not integrable).                              *)
(* - psi: beal_spectral_flag_psi fl bi of Beal/beal_spectral.ml is a         *)
(*   real_integral over the closed interval; that it is the integral of the  *)
(*   density over the band against the logarithmic Haar measure is the       *)
(*   theorem BEAL_SPECTRAL_FLAG_PSI_LOG_HAAR of                              *)
(*   Beal/beal_spectral_support_analytic.ml (with the density written out),  *)
(*   which is why that support file is needed here.                          *)
(* Inputs: Beal/beal_jet_bounds_strip.ml (beal_jets_strip_period; through    *)
(* it bands and the logarithmic Haar measure), Beal/beal_spectral_basic.ml   *)
(* (flags and psi), Beal/beal_spectral_support_analytic.ml (psi as an        *)
(* integral against the logarithmic Haar measure).                           *)
(* Lemmas (prefix BEAL_JB_FOLDING_): _FACTOR_CLAUSES, _FACTOR_GE_1,          *)
(* _SMALL_IFF (the equivalence inside BEAL_JETS_FOLD_SMALL),                 *)
(* _EXISTS_FOLD_LEMMA (the induction of BEAL_JETS_FOLD_EXISTS_FOLD),         *)
(* _POW_NEAR (x >= 1 lies between two consecutive powers of y > 1),          *)
(* _SHIFT_LE (the auxiliary step of BEAL_JETS_FOLD_TILE_UNIQUE),             *)
(* _INTEGRAL_UNIONS (the integral over a finite union of pairwise disjoint   *)
(* sets, from BEAL_MEAS_INTEGRAL_UNION).                                     *)
(* Arithmetic priority: real. The natural-number binders p, m, n are         *)
(* annotated or fixed by a constant.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_strip.ml";;
needs "Beal/beal_spectral_basic.ml";;
needs "Beal/beal_spectral_support_analytic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Frequency shifts, tiles, the fundamental period.                          *)
(* ------------------------------------------------------------------------- *)

(* The frequency shift factor *)
let beal_jets_factor = new_definition
 `beal_jets_factor (p:num) (m:num) = &p pow m`;;

let BEAL_JETS_FACTOR_POS = prove
 (`!(p:num) (m:num). prime p ==> &0 < beal_jets_factor p m`,
  ASM_SMT_TAC[beal_jets_factor; REAL_POW_LT; PRIME_IMP_NZ]);;

(* The band D shifted by the factor p^m *)
let beal_jets_tile = new_definition
 `beal_jets_tile (p:num) (D:beal_band) (m:num) =
    beal_band_scale D (beal_jets_factor p m)`;;

(* The fundamental period of the band, from lo to p * lo *)
let beal_jets_base = new_definition
 `beal_jets_base (p:num) (bi:beal_band) =
    beal_jets_strip_period p (beal_band_lo bi)`;;

(* the ends of the base *)
let BEAL_JETS_BASE = prove
 (`!(p:num) bi.
        prime p
        ==> beal_band_lo (beal_jets_base p bi) = beal_band_lo bi /\
            beal_band_hi (beal_jets_base p bi) = &p * beal_band_lo bi`,
  ASM_SMT_TAC[beal_jets_base; BEAL_JETS_STRIP_PERIOD; BEAL_BAND_POS]);;

(* ------------------------------------------------------------------------- *)
(* Folds.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* The type of a fold: the pair (parts, shifts) *)
new_type_abbrev("beal_fold",`:(beal_band->bool)#(beal_band->num->bool)`);;

let beal_jets_fold_parts = new_definition
 `beal_jets_fold_parts (ff:beal_fold) = FST ff`;;

let beal_jets_fold_shifts = new_definition
 `beal_jets_fold_shifts (ff:beal_fold) = SND ff`;;

(* The components of an explicit fold *)
let BEAL_JETS_FOLD_CLAUSES = prove
 (`!(pa:beal_band->bool) (sh:beal_band->num->bool).
        beal_jets_fold_parts (pa,sh) = pa /\
        beal_jets_fold_shifts (pa,sh) = sh`,
  REWRITE_TAC[beal_jets_fold_parts; beal_jets_fold_shifts]);;

(* The folds of the band bi. The conjuncts: parts is finite, shifts D is     *)
(* finite, then the conditions of BEAL_JETS_FOLD_SUB, _COVER, _DISJOINT,     *)
(* _IFF_MEM                                                                  *)
let beal_jets_fold = new_definition
 `beal_jets_fold (p:num) (bi:beal_band) (ff:beal_fold) <=>
    FINITE (beal_jets_fold_parts ff) /\
    (!D. FINITE (beal_jets_fold_shifts ff D)) /\
    (!D. D IN beal_jets_fold_parts ff
         ==> beal_band_le D (beal_jets_base p bi)) /\
    (!r. r IN beal_band_set (beal_jets_base p bi)
         ==> ?D. D IN beal_jets_fold_parts ff /\ r IN beal_band_set D) /\
    pairwise (\D D'. DISJOINT (beal_band_set D) (beal_band_set D'))
             (beal_jets_fold_parts ff) /\
    (!D r (m:num).
        D IN beal_jets_fold_parts ff /\ r IN beal_band_set D
        ==> (beal_jets_factor p m * r IN beal_band_set bi <=>
             m IN beal_jets_fold_shifts ff D))`;;

(* the parts of a fold are finitely many *)
let BEAL_JETS_FOLD_FINITE_PARTS = prove
 (`!(p:num) bi ff.
        beal_jets_fold p bi ff ==> FINITE (beal_jets_fold_parts ff)`,
  ASM_SMT_TAC[beal_jets_fold]);;

(* the shifts of every band are finitely many *)
let BEAL_JETS_FOLD_FINITE_SHIFTS = prove
 (`!(p:num) bi ff.
        beal_jets_fold p bi ff ==> (!D. FINITE (beal_jets_fold_shifts ff D))`,
  ASM_SMT_TAC[beal_jets_fold]);;

let BEAL_JETS_FOLD_SUB = prove
 (`!(p:num) bi ff.
        beal_jets_fold p bi ff
        ==> (!D. D IN beal_jets_fold_parts ff
                 ==> beal_band_le D (beal_jets_base p bi))`,
  ASM_SMT_TAC[beal_jets_fold]);;

let BEAL_JETS_FOLD_COVER = prove
 (`!(p:num) bi ff.
        beal_jets_fold p bi ff
        ==> (!r. r IN beal_band_set (beal_jets_base p bi)
                 ==> ?D. D IN beal_jets_fold_parts ff /\ r IN beal_band_set D)`,
  ASM_SMT_TAC[beal_jets_fold]);;

let BEAL_JETS_FOLD_DISJOINT = prove
 (`!(p:num) bi ff.
        beal_jets_fold p bi ff
        ==> pairwise (\D D'. DISJOINT (beal_band_set D) (beal_band_set D'))
                     (beal_jets_fold_parts ff)`,
  ASM_SMT_TAC[beal_jets_fold]);;

let BEAL_JETS_FOLD_IFF_MEM = prove
 (`!(p:num) bi ff.
        beal_jets_fold p bi ff
        ==> (!D r (m:num).
                D IN beal_jets_fold_parts ff /\ r IN beal_band_set D
                ==> (beal_jets_factor p m * r IN beal_band_set bi <=>
                     m IN beal_jets_fold_shifts ff D))`,
  ASM_SMT_TAC[beal_jets_fold]);;

let BEAL_JB_FOLDING_FACTOR_CLAUSES = prove
 (`!(p:num) (m:num). beal_jets_factor p 0 = &1 /\
        beal_jets_factor p (SUC m) = &p * beal_jets_factor p m`,
  REWRITE_TAC[beal_jets_factor; real_pow]);;

let BEAL_JB_FOLDING_FACTOR_GE_1 = prove
 (`!(p:num) (m:num). prime p ==> &1 <= beal_jets_factor p m`,
  ASM_SMT_TAC[beal_jets_factor; REAL_POW_LE_1; BEAL_JETS_PRIME_GT]);;

let BEAL_JB_FOLDING_SMALL_IFF = prove
 (`!(p:num) bi r (m:num).
        prime p /\ beal_band_hi bi <= &p * beal_band_lo bi /\
        r IN beal_band_set (beal_jets_base p bi)
        ==> (beal_jets_factor p m * r IN beal_band_set bi <=>
             m = 0 /\ r IN beal_band_set bi)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN
  ASM_SIMP_TAC[BEAL_BAND_MEM_IFF; BEAL_JETS_BASE] THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THEN
  ASM_REWRITE_TAC[BEAL_JB_FOLDING_FACTOR_CLAUSES; REAL_MUL_LID; NOT_SUC] THEN
  MATCH_MP_TAC(REAL_ARITH `h <= x ==> ~(l <= x /\ x < h)`) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&p * beal_band_lo bi` THEN
  ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * r` THEN
  ASM_SMT_TAC[REAL_LE_RMUL; BEAL_JB_FOLDING_FACTOR_GE_1; BEAL_BAND_POS]);;

let BEAL_JETS_FOLD_SMALL = prove
 (`!(p:num) bi.
        prime p /\ beal_band_hi bi <= &p * beal_band_lo bi
        ==> ?ff. beal_jets_fold p bi ff`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  ASSUME_TAC(SPEC_ALL BEAL_BAND_POS) THEN
  ASSUME_TAC(SPEC_ALL BEAL_BAND_LT) THEN
  MP_TAC(SPEC_ALL BEAL_JETS_BASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `bi:beal_band`] BEAL_JB_FOLDING_SMALL_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `beal_band_hi bi = &p * beal_band_lo bi` THENL
   [EXISTS_TAC `({bi:beal_band},(\D:beal_band. {0}))` THEN
    ASM_SMT_TAC[beal_jets_fold; BEAL_JETS_FOLD_CLAUSES; FINITE_SING; PAIRWISE_SING;
      BEAL_BAND_LE_IFF; BEAL_BAND_MEM_IFF];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_band_hi bi < &p * beal_band_lo bi` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `J = beal_band_mk (beal_band_hi bi) (&p * beal_band_lo bi)` THEN
  MP_TAC(SPECL [`beal_band_hi bi`; `&p * beal_band_lo bi`] BEAL_BAND_MK) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `~(J:beal_band = bi)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `({bi:beal_band,J},(\D:beal_band. if D = bi then {0} else {}))` THEN
  REWRITE_TAC[beal_jets_fold; BEAL_JETS_FOLD_CLAUSES; FINITE_INSERT;
              FINITE_EMPTY; PAIRWISE_INSERT; PAIRWISE_EMPTY; IN_INSERT;
              NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[FINITE_SING; FINITE_EMPTY];
    ASM_SMT_TAC[BEAL_BAND_LE_IFF];
    X_GEN_TAC `r:real` THEN REWRITE_TAC[BEAL_BAND_MEM_IFF] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC `r < beal_band_hi bi` THENL
     [EXISTS_TAC `bi:beal_band` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `J:beal_band` THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    X_GEN_TAC `E:beal_band` THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)) THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY;
                BEAL_BAND_MEM_IFF] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_SMT_TAC[BEAL_BAND_MEM_IFF]]);;

let BEAL_JB_FOLDING_EXISTS_FOLD_LEMMA = prove
 (`!(p:num).
        prime p
        ==> !(n:num) bi.
                beal_band_hi bi < &p pow n * beal_band_lo bi
                ==> ?ff. beal_jets_fold p bi ff`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  INDUCT_TAC THEN X_GEN_TAC `bi:beal_band` THENL
   [ASM_SMT_TAC[BEAL_BAND_LT];
    ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `beal_band_hi bi <= &p * beal_band_lo bi` THENL
   [MATCH_MP_TAC BEAL_JETS_FOLD_SMALL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASSUME_TAC(SPEC_ALL BEAL_BAND_POS) THEN
  SUBGOAL_THEN `&0 < &p` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `J = beal_band_mk (beal_band_lo bi) (beal_band_hi bi / &p)` THEN
  MP_TAC(SPECL [`beal_band_lo bi`; `beal_band_hi bi / &p`] BEAL_BAND_MK) THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `J:beal_band`) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    ASM_SMT_TAC[real_pow];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ff:beal_fold` MP_TAC) THEN
  SUBGOAL_THEN `beal_jets_base p J = beal_jets_base p bi` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_jets_base]; ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_jets_fold] THEN STRIP_TAC THEN
  EXISTS_TAC `(beal_jets_fold_parts ff,
               (\D:beal_band. 0 INSERT IMAGE SUC (beal_jets_fold_shifts ff D)))` THEN
  ASM_SIMP_TAC[BEAL_JETS_FOLD_CLAUSES; FINITE_INSERT; FINITE_IMAGE] THEN
  MAP_EVERY X_GEN_TAC [`D:beal_band`; `r:real`; `m:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_band_lo bi <= r /\ r < &p * beal_band_lo bi`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_band_le; BEAL_BAND_MEM_IFF; BEAL_JETS_BASE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`D:beal_band`; `r:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)
   (SPEC `m:num` num_CASES)
  THENL
   [ASM_SMT_TAC[BEAL_JB_FOLDING_FACTOR_CLAUSES; BEAL_BAND_MEM_IFF];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; NOT_SUC; IN_IMAGE; SUC_INJ; UNWIND_THM1] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[BEAL_BAND_MEM_IFF; REAL_LT_RDIV_EQ;
               BEAL_JB_FOLDING_FACTOR_CLAUSES] THEN
  MP_TAC(SPECL [`p:num`; `k:num`] BEAL_JB_FOLDING_FACTOR_GE_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `r <= beal_jets_factor p k * r /\
                beal_jets_factor p k * r <=
                &p * beal_jets_factor p k * r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `&1 * r <= x ==> r <= x`) THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL];
    ASM_SMT_TAC[]]);;

let BEAL_JETS_FOLD_EXISTS_FOLD = prove
 (`!(p:num) bi. prime p ==> ?ff. beal_jets_fold p bi ff`,
  MESON_TAC[BEAL_JETS_PRIME_GT; REAL_ARCH_POW; REAL_LT_LDIV_EQ; BEAL_BAND_POS;
            BEAL_JB_FOLDING_EXISTS_FOLD_LEMMA]);;

let BEAL_JETS_FOLD_TILE_LE = prove
 (`!(p:num) bi ff D (m:num).
        prime p /\ beal_jets_fold p bi ff /\
        D IN beal_jets_fold_parts ff /\ m IN beal_jets_fold_shifts ff D
        ==> beal_band_le (beal_jets_tile p D m) bi`,
  ASM_SMT_TAC[beal_band_le; beal_jets_tile; BEAL_BAND_MEM_SCALE;
    BEAL_JETS_FACTOR_POS; BEAL_JETS_FOLD_IFF_MEM; REAL_DIV_LMUL]);;

let BEAL_JB_FOLDING_POW_NEAR = prove
 (`!x y. &1 <= x /\ &1 < y ==> ?n:num. y pow n <= x /\ x < y pow (n + 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`y:real`; `x:real`] REAL_ARCH_POW) THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)
   (SPEC `n:num` num_CASES)
  THENL
   [ASM_MESON_TAC[real_pow; REAL_NOT_LT];
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN REWRITE_TAC[LT; REAL_NOT_LT] THEN
    DISCH_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[GSYM ADD1]]);;

let BEAL_JETS_FOLD_TILE_COVER = prove
 (`!(p:num) bi ff r.
        prime p /\ beal_jets_fold p bi ff /\ r IN beal_band_set bi
        ==> ?D (m:num). D IN beal_jets_fold_parts ff /\
                        m IN beal_jets_fold_shifts ff D /\
                        r IN beal_band_set (beal_jets_tile p D m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  ASSUME_TAC(SPEC_ALL BEAL_BAND_POS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [BEAL_BAND_MEM_IFF]) THEN
  MP_TAC(SPECL [`r / beal_band_lo bi`; `&p`] BEAL_JB_FOLDING_POW_NEAR) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ; REAL_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < beal_jets_factor p m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_JETS_FACTOR_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `r / beal_jets_factor p m IN beal_band_set (beal_jets_base p bi)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_BAND_MEM_IFF; BEAL_JETS_BASE; REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ;
     beal_jets_factor; REAL_POW_ADD];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `r / beal_jets_factor p m` o
    MATCH_MP BEAL_JETS_FOLD_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:beal_band` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`D:beal_band`; `m:num`] THEN
  ASM_SMT_TAC[beal_jets_tile; BEAL_BAND_MEM_SCALE; BEAL_JETS_FOLD_IFF_MEM;
    REAL_DIV_LMUL]);;

let BEAL_JB_FOLDING_SHIFT_LE = prove
 (`!(p:num) bi r (m:num) (n:num).
        prime p /\
        r / beal_jets_factor p m IN beal_band_set (beal_jets_base p bi) /\
        r / beal_jets_factor p n IN beal_band_set (beal_jets_base p bi)
        ==> n <= m`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  ASM_SIMP_TAC[BEAL_BAND_MEM_IFF; BEAL_JETS_BASE; REAL_LE_RDIV_EQ;
               REAL_LT_LDIV_EQ; BEAL_JETS_FACTOR_POS] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&p * beal_jets_factor p m <= beal_jets_factor p n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jets_factor; real_pow; REAL_POW_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_band_lo bi * (&p * beal_jets_factor p m) <=
    beal_band_lo bi * beal_jets_factor p n`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_BAND_POS];
    ASM_REAL_ARITH_TAC]);;

let BEAL_JETS_FOLD_TILE_UNIQUE = prove
 (`!(p:num) bi ff D E (m:num) (n:num) r.
        prime p /\ beal_jets_fold p bi ff /\
        D IN beal_jets_fold_parts ff /\ E IN beal_jets_fold_parts ff /\
        r IN beal_band_set (beal_jets_tile p D m) /\
        r IN beal_band_set (beal_jets_tile p E n)
        ==> D = E /\ m = n`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[beal_jets_tile; BEAL_BAND_MEM_SCALE; BEAL_JETS_FACTOR_POS] THEN
  ASM_SMT_TAC[BEAL_JETS_FOLD_SUB; beal_band_le; BEAL_JB_FOLDING_SHIFT_LE;
    BEAL_JETS_FOLD_DISJOINT; pairwise; DISJOINT; NOT_IN_EMPTY]);;

let BEAL_JB_FOLDING_INTEGRAL_UNIONS = prove
 (`!rho (f:real->real) (s:A->real->bool) k.
        FINITE k
        ==> (!i. i IN k ==> beal_meas_integrable_on rho (s i) f) /\
            (!i j. i IN k /\ j IN k /\ ~(i = j) ==> DISJOINT (s i) (s j))
            ==> beal_meas_integrable_on rho (UNIONS (IMAGE s k)) f /\
                beal_meas_integral_on rho (UNIONS (IMAGE s k)) f =
                sum k (\i. beal_meas_integral_on rho (s i) f)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; UNIONS_INSERT; SUM_CLAUSES;
              NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[beal_meas_integral_on; beal_meas_integrable_on;
                ABSOLUTELY_REAL_INTEGRABLE_ON_EMPTY; REAL_INTEGRAL_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `k:A->bool`] THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`rho:real->real`; `(s:A->real->bool) a`;
    `UNIONS (IMAGE (s:A->real->bool) k)`; `f:real->real`]
   BEAL_MEAS_INTEGRAL_UNION) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `(s:A->real->bool) a INTER UNIONS (IMAGE s k) = {}`
   (fun th -> REWRITE_TAC[th; REAL_NEGLIGIBLE_EMPTY]) THEN
  REWRITE_TAC[INTER_UNIONS; EMPTY_UNIONS; FORALL_IN_GSPEC; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[DISJOINT]);;

let BEAL_JETS_FOLD_SUM_INTEGRAL = prove
 (`!(p:num) bi ff (f:real->real).
        prime p /\ beal_jets_fold p bi ff /\
        (!D. beal_meas_integrable_on beal_prof_log_haar (beal_band_set D) f)
        ==> sum (beal_jets_fold_parts ff)
              (\D. sum (beal_jets_fold_shifts ff D)
                     (\m. beal_meas_integral_on beal_prof_log_haar
                            (beal_band_set (beal_jets_tile p D m)) f)) =
            beal_meas_integral_on beal_prof_log_haar (beal_band_set bi) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_PARTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_FOLD_FINITE_SHIFTS) THEN
  MP_TAC(ISPECL
   [`beal_jets_fold_parts ff`; `beal_jets_fold_shifts ff`;
    `\D (m:num). beal_meas_integral_on beal_prof_log_haar
                   (beal_band_set (beal_jets_tile p D m)) f`]
   SUM_SUM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `k = {D,(m:num) | D IN beal_jets_fold_parts ff /\
                     m IN beal_jets_fold_shifts ff D}` THEN
  MP_TAC(ISPECL
   [`beal_prof_log_haar`; `f:real->real`;
    `\(D,(m:num)). beal_band_set (beal_jets_tile p D m)`;
    `k:beal_band#num->bool`]
   BEAL_JB_FOLDING_INTEGRAL_UNIONS) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    ASM_SMT_TAC[DISJOINT; BEAL_JETS_FOLD_TILE_UNIQUE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `UNIONS (IMAGE (\(D,(m:num)). beal_band_set (beal_jets_tile p D m)) k) =
    beal_band_set bi`
  SUBST1_TAC THENL
   [EXPAND_TAC "k" THEN
    REWRITE_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE; EXISTS_IN_GSPEC] THEN
    ASM_SMT_TAC[BEAL_JETS_FOLD_TILE_LE; beal_band_le; SUBSET;
      BEAL_JETS_FOLD_TILE_COVER];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC SUM_EQ THEN EXPAND_TAC "k" THEN REWRITE_TAC[FORALL_IN_GSPEC]);;

let BEAL_JETS_FOLD_SUM_LEN = prove
 (`!(p:num) bi ff.
        prime p /\ beal_jets_fold p bi ff
        ==> sum (beal_jets_fold_parts ff)
              (\D. sum (beal_jets_fold_shifts ff D)
                     (\m. beal_band_len (beal_jets_tile p D m))) =
            beal_band_len bi`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `bi:beal_band`; `ff:beal_fold`; `\r:real. &1`]
    BEAL_JETS_FOLD_SUM_INTEGRAL) THEN
  ASM_REWRITE_TAC[BEAL_MEAS_INTEGRABLE_CONST; BEAL_BAND_LOG_HAAR_LT_TOP;
                  BEAL_MEAS_INTEGRAL_CONST; BEAL_BAND_LOG_HAAR_REAL;
                  REAL_MUL_RID]);;

let BEAL_JETS_FOLD_SUM_LEN_P = prove
 (`!(p:num) bi ff.
        prime p /\ beal_jets_fold p bi ff
        ==> sum (beal_jets_fold_parts ff)
              (\D. &(CARD (beal_jets_fold_shifts ff D)) * beal_band_len D) =
            beal_band_len bi`,
  ASM_SMT_TAC[BEAL_JETS_FOLD_FINITE_SHIFTS; BEAL_JETS_FOLD_SUM_LEN; SUM_EQ;
    beal_jets_tile; BEAL_BAND_LEN_SCALE; BEAL_JETS_FACTOR_POS; SUM_CONST]);;

let BEAL_JETS_FOLD_SUM_WIDTH = prove
 (`!(p:num) bi ff.
        prime p /\ beal_jets_fold p bi ff
        ==> sum (beal_jets_fold_parts ff)
              (\D. sum (beal_jets_fold_shifts ff D)
                     (\m. beal_band_width (beal_jets_tile p D m))) =
            beal_band_width bi`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `bi:beal_band`; `ff:beal_fold`; `inv:real->real`]
    BEAL_JETS_FOLD_SUM_INTEGRAL) THEN
  ASM_REWRITE_TAC[BEAL_BAND_INTEGRABLE_INV; BEAL_BAND_INTEGRAL_INV]);;

(* ------------------------------------------------------------------------- *)
(* The density of psi.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The integrand of psi *)
let beal_jets_density = new_definition
 `beal_jets_density (fl:beal_flag) (u:real) =
    min (beal_spectral_flag_w fl)
        (min (&2 * beal_spectral_flag_c fl / u - beal_spectral_flag_w fl)
             (beal_spectral_flag_d fl / u))`;;

let BEAL_JETS_FOLD_SUM_PSI = prove
 (`!(p:num) bi ff fl.
        prime p /\ beal_jets_fold p bi ff
        ==> sum (beal_jets_fold_parts ff)
              (\D. sum (beal_jets_fold_shifts ff D)
                     (\m. beal_spectral_flag_psi fl (beal_jets_tile p D m))) =
            beal_spectral_flag_psi fl bi`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GEN_ALL(CONJUNCT2(SPEC_ALL BEAL_SPECTRAL_FLAG_PSI_LOG_HAAR))] THEN
  MATCH_MP_TAC BEAL_JETS_FOLD_SUM_INTEGRAL THEN
  ASM_REWRITE_TAC[BEAL_SPECTRAL_FLAG_PSI_LOG_HAAR]);;

let BEAL_JETS_PSI_SCALE = prove
 (`!fl D q.
        &0 < q
        ==> beal_spectral_flag_psi fl (beal_band_scale D q) =
            beal_meas_integral_on beal_prof_log_haar (beal_band_set D)
              (\r. beal_jets_density fl (q * r))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GEN_ALL(CONJUNCT2(SPEC_ALL BEAL_SPECTRAL_FLAG_PSI_LOG_HAAR))] THEN
  MP_TAC(ISPECL
   [`q:real`; `beal_band_set (beal_band_scale D q)`; `beal_jets_density fl`]
   BEAL_PROF_LOG_HAAR_INTEGRAL_MUL_ON) THEN
  ASM_SIMP_TAC[BEAL_BAND_MUL_MEM_SCALE] THEN
  REWRITE_TAC[SET_RULE `{r:real | r IN s} = s`] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; beal_jets_density]);;

type_invention_error := false;;
