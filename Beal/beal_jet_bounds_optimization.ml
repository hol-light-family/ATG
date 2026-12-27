(* ========================================================================= *)
(* The design of the profiles for one tile request (a hot profile g, two     *)
(* shorter profiles h1, h2, an extra first-layer profile and its free part,  *)
(* with the inequalities between their tilts and the identity                *)
(* BEAL_JETS_DESIGN_NET for their areas against the spectral gain psi of     *)
(* the flag on the tile); strips given on a band; the net beal_jets_ample    *)
(* of the sufficiently large budgets; and the pointwise optimization that    *)
(* produces a design for every large height U and every ample budget         *)
(* (BEAL_JETS_DESIGN_EVENTUALLY).                                            *)
(*                                                                           *)
(*   :beal_design                  the tuple (g,h1,h2,extra,free) of five    *)
(*                                 functions, with the components            *)
(*                                 beal_jets_design_g, beal_jets_design_h1,  *)
(*                                 beal_jets_design_h2,                      *)
(*                                 beal_jets_design_extra,                   *)
(*                                 beal_jets_design_free                     *)
(*                                 (BEAL_JETS_DESIGN_CLAUSES)                *)
(*   beal_jets_design p b D m fl A U Z H B de                                *)
(*                                 de is a design for these parameters       *)
(*   beal_jets_ample p             the net of the sufficiently large budgets *)
(*                                 (BEAL_JETS_AMPLE_EVENTUALLY: what         *)
(*                                 eventually along it says)                 *)
(*                                                                           *)
(*   the conditions of a design    BEAL_JETS_DESIGN_HIGH, _TARGET, _ORDER,   *)
(*                                 _SHORTER, _FREE_LE, _COLD, _ALPHA,        *)
(*                                 _BETA1, _BETA2, _DERIV, _NET (and         *)
(*                                 BEAL_JETS_DESIGN_G, _H1, _H2, _EXTRA,     *)
(*                                 _FREE: the data are strips)               *)
(*   strips given on a band        BEAL_JETS_STRIP_ON_LE,                    *)
(*                                 _ON_TILT_LE, _ON_LE_TILT, _ON_CEIL_TILT,  *)
(*                                 _EXISTS_BAND                              *)
(*   the ample budgets             BEAL_JETS_AMPLE_GE,                       *)
(*                                 _AMPLE_SHIFTS, _AMPLE_RECT                *)
(*   the optimization              BEAL_JETS_DESIGN_INTEGRATE,               *)
(*                                 _EVENTUALLY                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A design has data (five strips) and the parameters b, D, m, fl, A, U,   *)
(*   Z, H, B: a tuple with the validity predicate beal_jets_design, whose    *)
(*   conjuncts are the typing of the data (strips of the budget b) and then  *)
(*   the eleven conditions. The prime p is an argument: beal_jets_factor p m *)
(*   and beal_jets_tile p D m need it. The flag is fl, with                  *)
(*   beal_spectral_flag_w fl, beal_spectral_flag_c fl,                       *)
(*   beal_spectral_flag_d fl, beal_spectral_flag_psi fl                      *)
(*   (Beal/beal_spectral.ml); Z is the Z of a clearing                       *)
(*   (beal_jets_clearing_big_z). That there is a design is                   *)
(*   ?de. beal_jets_design p b D m fl A U Z H B de.                          *)
(* - The notions of strips are beal_jets_strip_le, beal_jets_strip_ceil,     *)
(*   beal_jets_strip_on, beal_jets_strip_high, beal_jets_strip_tilt,         *)
(*   beal_jets_strip_rect, beal_jets_strip_area                              *)
(*   (Beal/beal_jet_bounds_strip.ml, Beal/beal_jet_bounds_aligned.ml,        *)
(*   Beal/beal_jet_bounds_frame.ml); beal_band_scale D q has &0 < q as a     *)
(*   hypothesis; the density, the factor and the tile are beal_jets_density, *)
(*   beal_jets_factor, beal_jets_tile (Beal/beal_jet_bounds_folding.ml).     *)
(* - beal_jets_ample p is a net (Tensor/lib_nets.ml: lib_net_of of a basis   *)
(*   closed under finite intersections) on the type beal_budget: the basis   *)
(*   consists of the sets of the valid budgets of p with energy, shifts and  *)
(*   n above given bounds. That Q holds for all ample budgets is             *)
(*   eventually (\b. Q b) (beal_jets_ample p), and                           *)
(*   BEAL_JETS_AMPLE_EVENTUALLY unfolds it: for some E, m, n, Q holds at     *)
(*   every budget b of p with E <= energy, m <= shifts,                      *)
(*   n <= beal_jets_budget_n b (only valid budgets are tested). That a       *)
(*   statement holds for all large real U is                                 *)
(*   eventually (\U. ..) at_posinfinity.                                     *)
(* - BEAL_JETS_STRIP_ON_LE, _ON_TILT_LE have beal_jets_strip b h for the     *)
(*   upper strip (its values are nonnegative); the lower function g needs    *)
(*   no typing, and BEAL_JETS_STRIP_ON_LE_TILT, _ON_CEIL_TILT                *)
(*   hold for all real functions.                                            *)
(* - BEAL_JETS_STRIP_EXISTS_BAND has beal_jets_budget p b; measurability is  *)
(*   real_measurable_on (:real).                                             *)
(* - BEAL_JETS_DESIGN_EVENTUALLY has prime p and BEAL_JETS_AMPLE_RECT no     *)
(*   hypothesis on p (the statements quantify over the valid budgets inside  *)
(*   the net).                                                               *)
(* Inputs: Beal/beal_jet_bounds_folding.ml (beal_jets_factor,                *)
(* beal_jets_tile, beal_jets_density; through it strips, bands, flags),      *)
(* Beal/beal_jet_bounds_aligned.ml (beal_jets_strip_high).                   *)
(* The proofs. BEAL_JETS_STRIP_EXISTS_BAND is the restriction of ph to the   *)
(* band (BEAL_PROF_IS_BAND_WINDOW at the bound energy / lo);                 *)
(* BEAL_JETS_DESIGN_INTEGRATE is the linearity of the integral over the      *)
(* band (BEAL_JETS_STRIP_ON_AREA_EQ, BEAL_JETS_PSI_SCALE, the constant and   *)
(* the inverse by BEAL_BAND_LOG_HAAR_REAL, BEAL_BAND_INTEGRAL_INV);          *)
(* BEAL_JETS_DESIGN_EVENTUALLY takes the thresholds                          *)
(* max (H / lo) (A + w / 2 + B / lo) for U and energy hi * U + 2 Z / q for   *)
(* the budget, and four strips g, h, u, k on the band; the pointwise         *)
(* inequalities are one call of linear arithmetic each, after the products   *)
(* with the inverses of q and r are made explicit.                           *)
(* Arithmetic priority: real. The natural-number binders p, m, n are         *)
(* annotated.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 38 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_folding.ml";;
needs "Beal/beal_jet_bounds_aligned.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Designs.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* The type of a design: the five profiles (g, h1, h2, extra, free) *)
new_type_abbrev("beal_design",
 `:(real->real)#(real->real)#(real->real)#(real->real)#(real->real)`);;

(* The hot profile *)
let beal_jets_design_g = new_definition
 `beal_jets_design_g (de:beal_design) = FST de`;;

let beal_jets_design_h1 = new_definition
 `beal_jets_design_h1 (de:beal_design) = FST(SND de)`;;

let beal_jets_design_h2 = new_definition
 `beal_jets_design_h2 (de:beal_design) = FST(SND(SND de))`;;

(* The extra profile on beta *)
let beal_jets_design_extra = new_definition
 `beal_jets_design_extra (de:beal_design) = FST(SND(SND(SND de)))`;;

(* Its free part *)
let beal_jets_design_free = new_definition
 `beal_jets_design_free (de:beal_design) = SND(SND(SND(SND de)))`;;

(* The components of an explicit design *)
let BEAL_JETS_DESIGN_CLAUSES = prove
 (`!(g:real->real) (h1:real->real) (h2:real->real) (u:real->real)
    (w:real->real).
        beal_jets_design_g (g,h1,h2,u,w) = g /\
        beal_jets_design_h1 (g,h1,h2,u,w) = h1 /\
        beal_jets_design_h2 (g,h1,h2,u,w) = h2 /\
        beal_jets_design_extra (g,h1,h2,u,w) = u /\
        beal_jets_design_free (g,h1,h2,u,w) = w`,
  REWRITE_TAC[beal_jets_design_g; beal_jets_design_h1; beal_jets_design_h2;
              beal_jets_design_extra; beal_jets_design_free]);;

(* The design conditions. The conjuncts: g, h1, h2, extra, free are strips   *)
(* of the budget b; then, in this order, the conditions of                   *)
(* BEAL_JETS_DESIGN_HIGH, _TARGET, _ORDER, _SHORTER, _FREE_LE, _COLD,        *)
(* _ALPHA, _BETA1, _BETA2, _DERIV, _NET                                      *)
let beal_jets_design = new_definition
 `beal_jets_design (p:num) (b:beal_budget) (D:beal_band) (m:num)
                   (fl:beal_flag) (A:real) (U:real) (Z:real) (H:real)
                   (B:real) (de:beal_design) <=>
    beal_jets_strip b (beal_jets_design_g de) /\
    beal_jets_strip b (beal_jets_design_h1 de) /\
    beal_jets_strip b (beal_jets_design_h2 de) /\
    beal_jets_strip b (beal_jets_design_extra de) /\
    beal_jets_strip b (beal_jets_design_free de) /\
    beal_jets_strip_high (beal_jets_design_g de) D H /\
    beal_jets_strip_le (beal_jets_strip_rect b D U)
      (beal_jets_strip_tilt (beal_jets_design_g de) ((&2 * Z) / beal_jets_factor p m)) /\
    beal_jets_strip_le (beal_jets_design_h2 de) (beal_jets_design_h1 de) /\
    beal_jets_strip_le (beal_jets_design_h1 de)
      (beal_jets_strip_tilt (beal_jets_design_g de) B) /\
    beal_jets_strip_le (beal_jets_design_free de) (beal_jets_design_extra de) /\
    beal_jets_strip_ceil (beal_jets_design_free de) (A - beal_spectral_flag_w fl / &2) /\
    beal_jets_strip_ceil
      (beal_jets_strip_tilt (beal_jets_design_h1 de) (Z / beal_jets_factor p m))
      (A + beal_spectral_flag_w fl / &2) /\
    beal_jets_strip_le
      (beal_jets_strip_tilt (beal_jets_design_h1 de)
         ((Z + beal_spectral_flag_c fl) / beal_jets_factor p m))
      (beal_jets_design_extra de) /\
    beal_jets_strip_ceil
      (beal_jets_strip_tilt (beal_jets_design_h2 de)
         ((Z + beal_spectral_flag_c fl) / beal_jets_factor p m))
      (A - beal_spectral_flag_w fl / &2) /\
    beal_jets_strip_le
      (beal_jets_strip_tilt (beal_jets_design_h2 de)
         ((Z + beal_spectral_flag_d fl) / beal_jets_factor p m))
      (beal_jets_design_extra de) /\
    &2 * beal_jets_strip_area (beal_jets_design_g de) -
    (beal_jets_strip_area (beal_jets_design_h1 de) +
     beal_jets_strip_area (beal_jets_design_h2 de)) +
    (beal_jets_strip_area (beal_jets_design_extra de) -
     beal_jets_strip_area (beal_jets_design_free de)) =
    &2 * (U - A) * beal_band_len D +
    (&2 * Z) / beal_jets_factor p m * beal_band_width D -
    beal_spectral_flag_psi fl (beal_jets_tile p D m)`;;

(* the component g is a strip *)
let BEAL_JETS_DESIGN_G = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip b (beal_jets_design_g de)`,
  ASM_SMT_TAC[beal_jets_design]);;

(* the component h1 is a strip *)
let BEAL_JETS_DESIGN_H1 = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip b (beal_jets_design_h1 de)`,
  ASM_SMT_TAC[beal_jets_design]);;

(* the component h2 is a strip *)
let BEAL_JETS_DESIGN_H2 = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip b (beal_jets_design_h2 de)`,
  ASM_SMT_TAC[beal_jets_design]);;

(* the component extra is a strip *)
let BEAL_JETS_DESIGN_EXTRA = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip b (beal_jets_design_extra de)`,
  ASM_SMT_TAC[beal_jets_design]);;

(* the component free is a strip *)
let BEAL_JETS_DESIGN_FREE = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip b (beal_jets_design_free de)`,
  ASM_SMT_TAC[beal_jets_design]);;

let BEAL_JETS_DESIGN_HIGH = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip_high (beal_jets_design_g de) D H`,
  ASM_SMT_TAC[beal_jets_design]);;

let BEAL_JETS_DESIGN_TARGET = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip_le (beal_jets_strip_rect b D U)
              (beal_jets_strip_tilt (beal_jets_design_g de) ((&2 * Z) / beal_jets_factor p m))`,
  ASM_SMT_TAC[beal_jets_design]);;

let BEAL_JETS_DESIGN_ORDER = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip_le (beal_jets_design_h2 de) (beal_jets_design_h1 de)`,
  ASM_SMT_TAC[beal_jets_design]);;

let BEAL_JETS_DESIGN_SHORTER = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip_le (beal_jets_design_h1 de)
              (beal_jets_strip_tilt (beal_jets_design_g de) B)`,
  ASM_SMT_TAC[beal_jets_design]);;

let BEAL_JETS_DESIGN_FREE_LE = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip_le (beal_jets_design_free de) (beal_jets_design_extra de)`,
  ASM_SMT_TAC[beal_jets_design]);;

let BEAL_JETS_DESIGN_COLD = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip_ceil (beal_jets_design_free de) (A - beal_spectral_flag_w fl / &2)`,
  ASM_SMT_TAC[beal_jets_design]);;

let BEAL_JETS_DESIGN_ALPHA = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip_ceil
              (beal_jets_strip_tilt (beal_jets_design_h1 de) (Z / beal_jets_factor p m))
              (A + beal_spectral_flag_w fl / &2)`,
  ASM_SMT_TAC[beal_jets_design]);;

let BEAL_JETS_DESIGN_BETA1 = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip_le
              (beal_jets_strip_tilt (beal_jets_design_h1 de)
                 ((Z + beal_spectral_flag_c fl) / beal_jets_factor p m))
              (beal_jets_design_extra de)`,
  ASM_SMT_TAC[beal_jets_design]);;

let BEAL_JETS_DESIGN_BETA2 = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip_ceil
              (beal_jets_strip_tilt (beal_jets_design_h2 de)
                 ((Z + beal_spectral_flag_c fl) / beal_jets_factor p m))
              (A - beal_spectral_flag_w fl / &2)`,
  ASM_SMT_TAC[beal_jets_design]);;

let BEAL_JETS_DESIGN_DERIV = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> beal_jets_strip_le
              (beal_jets_strip_tilt (beal_jets_design_h2 de)
                 ((Z + beal_spectral_flag_d fl) / beal_jets_factor p m))
              (beal_jets_design_extra de)`,
  ASM_SMT_TAC[beal_jets_design]);;

let BEAL_JETS_DESIGN_NET = prove
 (`!(p:num) b D (m:num) fl A U Z H B (de:beal_design).
        beal_jets_design p b D m fl A U Z H B de
        ==> &2 * beal_jets_strip_area (beal_jets_design_g de) -
            (beal_jets_strip_area (beal_jets_design_h1 de) +
             beal_jets_strip_area (beal_jets_design_h2 de)) +
            (beal_jets_strip_area (beal_jets_design_extra de) -
             beal_jets_strip_area (beal_jets_design_free de)) =
            &2 * (U - A) * beal_band_len D +
            (&2 * Z) / beal_jets_factor p m * beal_band_width D -
            beal_spectral_flag_psi fl (beal_jets_tile p D m)`,
  ASM_SMT_TAC[beal_jets_design]);;

(* ------------------------------------------------------------------------- *)
(* Strips given on a band.                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_STRIP_ON_LE = prove
 (`!b (g:real->real) h D.
        beal_jets_strip b h /\ beal_jets_strip_on g D /\
        (!r. r IN beal_band_set D ==> g r <= h r)
        ==> beal_jets_strip_le g h`,
  ASM_SMT_TAC[beal_jets_strip_le; beal_jets_strip_on; BEAL_JETS_STRIP_NONNEG]);;

let BEAL_JETS_STRIP_ON_TILT_LE = prove
 (`!b (g:real->real) h D t.
        beal_jets_strip b h /\ beal_jets_strip_on g D /\ &0 <= t /\
        (!r. r IN beal_band_set D ==> g r <= h r + t / r)
        ==> beal_jets_strip_le (beal_jets_strip_tilt g t) h`,
  ASM_SMT_TAC[beal_jets_strip_le; beal_jets_strip_on; beal_jets_strip_tilt;
    BEAL_JETS_STRIP_NONNEG]);;

let BEAL_JETS_STRIP_ON_LE_TILT = prove
 (`!(g:real->real) (h:real->real) D t.
        beal_jets_strip_on g D /\ &0 <= t /\
        (!r. r IN beal_band_set D ==> g r <= h r - t / r)
        ==> beal_jets_strip_le g (beal_jets_strip_tilt h t)`,
  ASM_SMT_TAC[beal_jets_strip_le; beal_jets_strip_on; beal_jets_strip_tilt; REAL_LE_DIV;
    BEAL_BAND_MEM_POS]);;

let BEAL_JETS_STRIP_ON_CEIL_TILT = prove
 (`!(g:real->real) D t v.
        beal_jets_strip_on g D /\ &0 <= t /\ &0 <= v /\
        (!r. r IN beal_band_set D ==> g r <= v + t / r)
        ==> beal_jets_strip_ceil (beal_jets_strip_tilt g t) v`,
  ASM_SMT_TAC[beal_jets_strip_ceil; beal_jets_strip_on; beal_jets_strip_tilt]);;

let BEAL_JETS_STRIP_EXISTS_BAND = prove
 (`!(p:num) b D (ph:real->real).
        beal_jets_budget p b /\ ph real_measurable_on (:real) /\
        (!r. r IN beal_band_set D ==> &0 <= ph r) /\
        (!r. r IN beal_band_set D ==> r * ph r <= beal_jets_budget_energy b)
        ==> ?g. beal_jets_strip b g /\ beal_jets_strip_on g D /\
                (!r. r IN beal_band_set D ==> g r = ph r)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\r:real. if r IN beal_band_set D then (ph:real->real) r else &0` THEN
  REWRITE_TAC[beal_jets_strip; beal_jets_strip_on] THEN SIMP_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_POS) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PROF_IS_BAND_WINDOW THEN
    MAP_EVERY EXISTS_TAC
     [`beal_band_set D`; `beal_jets_budget_energy b / beal_band_lo D`] THEN
    REWRITE_TAC[BEAL_BAND_IS_BAND] THEN SIMP_TAC[] THEN
    ASM_SIMP_TAC[REAL_MEASURABLE_ON_RESTRICT; BEAL_BAND_MEASURABLE_SET] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    SIMP_TAC[REAL_LE_RDIV_EQ; BEAL_BAND_POS] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `r * (ph:real->real) r` THEN
    ASM_SMT_TAC[REAL_LE_RMUL; BEAL_BAND_MEM_IFF];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[BEAL_BAND_MEM_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The net of the sufficiently large budgets.                                *)
(* ------------------------------------------------------------------------- *)

(* The net of the sufficiently large budgets *)
let beal_jets_ample = new_definition
 `beal_jets_ample (p:num) =
    lib_net_of
      {s | ?E (m:num) (n:num).
              s = {b | beal_jets_budget p b /\
                       E <= beal_jets_budget_energy b /\
                       m <= beal_jets_budget_shifts b /\
                       n <= beal_jets_budget_n b}}`;;

(* What eventually along beal_jets_ample p says *)
let BEAL_JETS_AMPLE_EVENTUALLY = prove
 (`!(p:num) (Q:beal_budget->bool).
        eventually Q (beal_jets_ample p) <=>
        ?E (m:num) (n:num).
            !b. beal_jets_budget p b /\
                E <= beal_jets_budget_energy b /\
                m <= beal_jets_budget_shifts b /\
                n <= beal_jets_budget_n b
                ==> Q b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_jets_ample] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LIB_EVENTUALLY_NET_OF o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`max E E'`; `MAX m m'`; `MAX n n'`] THEN
    ASM_REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(TAUT `~p /\ (q <=> r) ==> (p \/ q <=> r)`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `s:beal_budget->bool`
      (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `E:real` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    EXISTS_TAC
     `{b | beal_jets_budget p b /\ E <= beal_jets_budget_energy b /\
           m <= beal_jets_budget_shifts b /\ n <= beal_jets_budget_n b}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`E:real`; `m:num`; `n:num`] THEN REWRITE_TAC[]]);;

let BEAL_JETS_AMPLE_GE = prove
 (`!(p:num) E (m:num) (n:num).
        eventually
         (\b. E <= beal_jets_budget_energy b /\
              m <= beal_jets_budget_shifts b /\
              n <= beal_jets_budget_n b)
         (beal_jets_ample p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_JETS_AMPLE_EVENTUALLY] THEN
  MAP_EVERY EXISTS_TAC [`E:real`; `m:num`; `n:num`] THEN SIMP_TAC[]);;

let BEAL_JETS_AMPLE_SHIFTS = prove
 (`!(p:num) (m:num).
        eventually (\b. m <= beal_jets_budget_shifts b) (beal_jets_ample p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_JETS_AMPLE_EVENTUALLY] THEN
  MAP_EVERY EXISTS_TAC [`&0`; `m:num`; `0`] THEN SIMP_TAC[]);;

let BEAL_JETS_AMPLE_RECT = prove
 (`!(p:num) D t.
        &0 <= t
        ==> eventually
             (\b. beal_jets_strip_flat (beal_jets_strip_rect b D t) D t)
             (beal_jets_ample p)`,
  MESON_TAC[BEAL_JETS_AMPLE_EVENTUALLY; BEAL_JETS_STRIP_RECT_FLAT]);;

(* ------------------------------------------------------------------------- *)
(* The optimization.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The identity of the areas from the pointwise identity on the band *)
let BEAL_JETS_DESIGN_INTEGRATE = prove
 (`!b D g h1 h2 u w fl q a c.
        beal_jets_strip b g /\ beal_jets_strip b h1 /\ beal_jets_strip b h2 /\
        beal_jets_strip b u /\ beal_jets_strip b w /\
        beal_jets_strip_on g D /\ beal_jets_strip_on h1 D /\
        beal_jets_strip_on h2 D /\ beal_jets_strip_on u D /\
        beal_jets_strip_on w D /\
        &0 < q /\
        (!r. r IN beal_band_set D
             ==> a + c * inv r -
                 (&2 * g r - (h1 r + h2 r) + (u r - w r)) =
                 beal_jets_density fl (q * r))
        ==> &2 * beal_jets_strip_area g -
            (beal_jets_strip_area h1 + beal_jets_strip_area h2) +
            (beal_jets_strip_area u - beal_jets_strip_area w) =
            a * beal_band_len D + c * beal_band_width D -
            beal_spectral_flag_psi fl (beal_band_scale D q)`,
  let lin th fs =
    MP_TAC(ISPECL ([`beal_prof_log_haar`; `beal_band_set D`] @ fs) th) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. beal_jets_strip b f
        ==> beal_meas_integrable_on beal_prof_log_haar (beal_band_set D) f`
  (LABEL_TAC "int") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_SUBSET THEN
    EXISTS_TAC `(:real)` THEN
    ASM_SMT_TAC[BEAL_BAND_MEASURABLE_SET; BEAL_JETS_STRIP_INTEGRAL];
    ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`b:beal_budget`; t; `D:beal_band`]
      BEAL_JETS_STRIP_ON_AREA_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     (mk_comb(`beal_meas_integrable_on beal_prof_log_haar (beal_band_set D)`,
              t))
     ASSUME_TAC THENL
     [USE_THEN "int" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC])
   [`g:real->real`; `h1:real->real`; `h2:real->real`; `u:real->real`;
    `w:real->real`] THEN
  ASM_SIMP_TAC[BEAL_JETS_PSI_SCALE] THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`beal_prof_log_haar`] o MATCH_MP BEAL_MEAS_INTEGRAL_CONGR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  SUBGOAL_THEN
   `beal_meas_integrable_on beal_prof_log_haar (beal_band_set D)
      (\r:real. &2 * (g:real->real) r - ((h1:real->real) r + (h2:real->real) r) +
                ((u:real->real) r - (w:real->real) r)) /\
    beal_meas_integrable_on beal_prof_log_haar (beal_band_set D)
      (\r:real. &2 * (g:real->real) r - ((h1:real->real) r + (h2:real->real) r)) /\
    beal_meas_integrable_on beal_prof_log_haar (beal_band_set D)
      (\r:real. (u:real->real) r - (w:real->real) r) /\
    beal_meas_integrable_on beal_prof_log_haar (beal_band_set D)
      (\r:real. &2 * (g:real->real) r) /\
    beal_meas_integrable_on beal_prof_log_haar (beal_band_set D)
      (\r:real. (h1:real->real) r + (h2:real->real) r) /\
    beal_meas_integrable_on beal_prof_log_haar (beal_band_set D)
      (\r:real. a:real) /\
    beal_meas_integrable_on beal_prof_log_haar (beal_band_set D)
      (\r:real. c * inv r)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(FIRST
     [MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_ADD THEN CONJ_TAC;
      MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_SUB THEN CONJ_TAC;
      MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_CMUL]) THEN
    ASM_REWRITE_TAC[BEAL_BAND_INTEGRABLE_INV;
                BEAL_MEAS_INTEGRABLE_CONST; BEAL_BAND_LOG_HAAR_LT_TOP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_meas_integrable_on beal_prof_log_haar (beal_band_set D)
      (\r:real. c * inv r -
                (&2 * (g:real->real) r - ((h1:real->real) r + (h2:real->real) r) +
                ((u:real->real) r - (w:real->real) r)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  lin BEAL_MEAS_INTEGRAL_ADD
   [`\r:real. a:real`;
    `\r:real. c * inv r -
              (&2 * (g:real->real) r - ((h1:real->real) r + (h2:real->real) r) +
                ((u:real->real) r - (w:real->real) r))`] THEN
  lin BEAL_MEAS_INTEGRAL_SUB
   [`\r:real. c * inv r`;
    `\r:real. &2 * (g:real->real) r - ((h1:real->real) r + (h2:real->real) r) +
                ((u:real->real) r - (w:real->real) r)`] THEN
  ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_ADD; BEAL_MEAS_INTEGRAL_SUB; BEAL_MEAS_INTEGRAL_CMUL;
    BEAL_MEAS_INTEGRAL_CONST; BEAL_BAND_INTEGRAL_INV; BEAL_BAND_LOG_HAAR_REAL]);;

(* For every large height U and every ample budget there is a design         *)
let BEAL_JETS_DESIGN_EVENTUALLY = prove
 (`!(p:num) D (m:num) fl A Z H B.
        prime p /\
        beal_spectral_flag_w fl / &2 <= A /\ &0 <= Z /\
        &0 <= Z + beal_spectral_flag_d fl /\ &0 <= B
        ==> eventually
             (\U. eventually
                   (\b. ?de. beal_jets_design p b D m fl A U Z H B de)
                   (beal_jets_ample p))
             at_posinfinity`,
  let meas_tac =
    REPEAT(FIRST
     [MATCH_ACCEPT_TAC REAL_MEASURABLE_ON_CONST;
      MATCH_ACCEPT_TAC BEAL_PROF_MEASURABLE_DIV;
      MATCH_MP_TAC REAL_MEASURABLE_ON_ADD THEN CONJ_TAC;
      MATCH_MP_TAC REAL_MEASURABLE_ON_SUB THEN CONJ_TAC;
      MATCH_MP_TAC REAL_MEASURABLE_ON_MAX THEN CONJ_TAC;
      MATCH_MP_TAC REAL_MEASURABLE_ON_MIN THEN CONJ_TAC;
      MATCH_MP_TAC REAL_MEASURABLE_ON_LMUL])
  and pw_tac =
    USE_THEN "pw" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) in
  let point_tac =
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN pw_tac THEN ASM_SIMP_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
       let c = concl th in
       is_binary "real_le" c || is_binary "real_lt" c))) THEN
    REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC in
  let create_tac ph gv =
    USE_THEN "create" (MP_TAC o SPEC ph) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [meas_tac; ALL_TAC] THEN BETA_TAC THEN point_tac;
      BETA_TAC THEN DISCH_THEN(X_CHOOSE_THEN gv STRIP_ASSUME_TAC)] in
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_W_NONNEG) THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_FLAG_C_NONNEG) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_LT) THEN
  ABBREV_TAC `wf = beal_spectral_flag_w fl` THEN
  ABBREV_TAC `cf = beal_spectral_flag_c fl` THEN
  ABBREV_TAC `df = beal_spectral_flag_d fl` THEN
  ABBREV_TAC `l = beal_band_lo D` THEN
  ABBREV_TAC `hh = beal_band_hi D` THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `q = beal_jets_factor p m` THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_FACTOR_POS];
    ALL_TAC] THEN
  (* the height U and the budget b *)
  REWRITE_TAC[BEAL_PROF_EVENTUALLY_AT_TOP] THEN
  EXISTS_TAC `max (H / l) ((A + wf / &2) + B / l)` THEN
  X_GEN_TAC `U:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_JETS_AMPLE_EVENTUALLY] THEN
  MAP_EVERY EXISTS_TAC [`hh * U + (&2 * Z) / q`; `0`; `0`] THEN
  X_GEN_TAC `b:beal_budget` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `H <= U * l /\ &0 <= B / l /\ &0 <= (&2 * Z) / q /\ &0 <= Z / q /\
    &0 <= (Z + cf) / q /\ &0 <= (Z + df) / q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ; REAL_LE_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A - wf / &2 /\ A + wf / &2 <= U /\ &0 <= U`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* the pointwise facts on the band *)
  SUBGOAL_THEN
   `!r. r IN beal_band_set D
        ==> &0 < r /\ l <= r /\ r <= hh /\
            &0 <= Z * inv q * inv r /\ &0 <= cf * inv q * inv r /\
            &0 <= (Z + df) * inv q * inv r /\ B * inv r <= B * inv l`
  (LABEL_TAC "pw") THENL
   [ASM_SMT_TAC[BEAL_BAND_MEM_IFF; REAL_LE_MUL;
     REAL_LE_INV_EQ; REAL_LE_LMUL; REAL_LE_INV2];
    ALL_TAC] THEN
  (* a strip on the band with given values below the hot one *)
  SUBGOAL_THEN
   `!ph. ph real_measurable_on (:real) /\
         (!r. r IN beal_band_set D
              ==> &0 <= ph r /\ ph r <= U + ((&2 * Z) / q) / r)
         ==> ?g. beal_jets_strip b g /\ beal_jets_strip_on g D /\
                 (!r. r IN beal_band_set D ==> g r = ph r)`
  (LABEL_TAC "create") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_STRIP_EXISTS_BAND THEN
    EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN pw_tac THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `r * (U + ((&2 * Z) / q) / r)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `r * (U + ((&2 * Z) / q) / r) = r * U + (&2 * Z) / q`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `hh * U + (&2 * Z) / q` THEN ASM_SMT_TAC[REAL_LE_RADD; REAL_LE_RMUL];
    ALL_TAC] THEN
  (* the four strips g, h, u, k *)
  create_tac `\r:real. U + ((&2 * Z) / q) / r` `g:real->real` THEN
  create_tac `\r:real. (A + wf / &2) + (Z / q) / r` `h:real->real` THEN
  create_tac `\r:real. max (A - wf / &2) ((A + wf / &2) - (cf / q) / r)`
             `u:real->real` THEN
  create_tac
   `\r:real. (max (A - wf / &2) ((A + wf / &2) - (cf / q) / r) + (Z / q) / r) +
             min wf (min (&2 * ((cf / q) / r) - wf) ((df / q) / r))`
   `k:real->real` THEN
  (* the two rectangles *)
  SUBGOAL_THEN
   `!t. &0 <= t /\ t <= U
        ==> beal_jets_strip b (beal_jets_strip_rect b D t) /\
            beal_jets_strip_flat (beal_jets_strip_rect b D t) D t /\
            beal_jets_strip_on (beal_jets_strip_rect b D t) D /\
            (!r. r IN beal_band_set D ==> beal_jets_strip_rect b D t r = t)`
  (LABEL_TAC "rect") THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `beal_jets_strip b (beal_jets_strip_rect b D t)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[BEAL_JETS_STRIP_RECT];
      ALL_TAC] THEN
    SUBGOAL_THEN `beal_jets_strip_flat (beal_jets_strip_rect b D t) D t`
    ASSUME_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_STRIP_RECT_FLAT THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `hh * U:real` THEN
      ASM_SMT_TAC[REAL_LE_LMUL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_JETS_STRIP_FLAT_ON_BAND];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_STRIP_FLAT_OF_MEM THEN
      EXISTS_TAC `D:beal_band` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "rect" (MP_TAC o SPEC `U:real`) THEN
  USE_THEN "rect" (MP_TAC o SPEC `A - wf / &2`) THEN
  REMOVE_THEN "rect" (K ALL_TAC) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `!r. beal_jets_density fl (q * r) =
        min wf (min (&2 * ((cf / q) / r) - wf) ((df / q) / r))`
  (LABEL_TAC "dens") THENL
   [ASM_REWRITE_TAC[beal_jets_density; real_div; REAL_INV_MUL;
                    REAL_MUL_ASSOC];
    ALL_TAC] THEN
  (* the design and its conditions *)
  EXISTS_TAC
   `(g,h,k,u,beal_jets_strip_rect b D (A - wf / &2)):beal_design` THEN
  REWRITE_TAC[beal_jets_design; BEAL_JETS_DESIGN_CLAUSES; beal_jets_tile] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* high *)
    ASM_REWRITE_TAC[beal_jets_strip_high] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN pw_tac THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `r * (U + ((&2 * Z) / q) / r) = r * U + (&2 * Z) / q`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `l * U <= r * U` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    (* target *)
    MATCH_MP_TAC BEAL_JETS_STRIP_ON_LE_TILT THEN EXISTS_TAC `D:beal_band` THEN
    ASM_REWRITE_TAC[] THEN point_tac;
    (* order *)
    MATCH_MP_TAC BEAL_JETS_STRIP_ON_LE THEN
    MAP_EVERY EXISTS_TAC [`b:beal_budget`; `D:beal_band`] THEN
    ASM_REWRITE_TAC[] THEN point_tac;
    (* shorter *)
    MATCH_MP_TAC BEAL_JETS_STRIP_ON_LE_TILT THEN EXISTS_TAC `D:beal_band` THEN
    ASM_REWRITE_TAC[] THEN point_tac;
    (* free below extra *)
    MATCH_MP_TAC BEAL_JETS_STRIP_ON_LE THEN
    MAP_EVERY EXISTS_TAC [`b:beal_budget`; `D:beal_band`] THEN
    ASM_REWRITE_TAC[] THEN point_tac;
    (* cold *)
    ASM_SIMP_TAC[BEAL_JETS_STRIP_FLAT_CEIL];
    (* alpha *)
    MATCH_MP_TAC BEAL_JETS_STRIP_ON_CEIL_TILT THEN EXISTS_TAC `D:beal_band` THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; point_tac];
    (* beta1 *)
    MATCH_MP_TAC BEAL_JETS_STRIP_ON_TILT_LE THEN
    MAP_EVERY EXISTS_TAC [`b:beal_budget`; `D:beal_band`] THEN
    ASM_REWRITE_TAC[] THEN point_tac;
    (* beta2 *)
    MATCH_MP_TAC BEAL_JETS_STRIP_ON_CEIL_TILT THEN EXISTS_TAC `D:beal_band` THEN
    ASM_REWRITE_TAC[] THEN point_tac;
    (* deriv *)
    MATCH_MP_TAC BEAL_JETS_STRIP_ON_TILT_LE THEN
    MAP_EVERY EXISTS_TAC [`b:beal_budget`; `D:beal_band`] THEN
    ASM_REWRITE_TAC[] THEN point_tac;
    (* net *)
    MP_TAC(ISPECL
     [`b:beal_budget`; `D:beal_band`; `g:real->real`; `h:real->real`;
      `k:real->real`; `u:real->real`;
      `beal_jets_strip_rect b D (A - wf / &2)`; `fl:beal_flag`; `q:real`;
      `&2 * (U - A)`; `(&2 * Z) / q`] BEAL_JETS_DESIGN_INTEGRATE) THEN
    ASM_SMT_TAC[]]);;

type_invention_error := false;;
