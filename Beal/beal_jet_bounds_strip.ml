(* ========================================================================= *)
(* The calculus of strips (window profiles within an energy budget): support *)
(* on a band, height bounds, the lattice of strips, the operations clip,     *)
(* rect, lower, cool, tilt, cut, strips supported on a fundamental period    *)
(* with the induction principle over disjoint joins                          *)
(* (BEAL_JETS_STRIP_INDUCTION_SIMPLE), the area, and the reflection of a     *)
(* strip to a tiny rectangle (BEAL_JETS_STRIP_REFLECT).                      *)
(*                                                                           *)
(* The constants (the theorems are BEAL_JETS_STRIP_...):                     *)
(*   beal_jets_strip_on g D        g is supported on the band D              *)
(*   beal_jets_strip_ceil g t      the height bound t                        *)
(*   beal_jets_strip_le f g        the order of strips (laws _LE_REFL,       *)
(*                                 _LE_TRANS)                                *)
(*   beal_jets_strip_bot           the zero strip (_BOT: a strip)            *)
(*   beal_jets_strip_sup f g, beal_jets_strip_inf f g                        *)
(*                                 the sup and the inf (_SUP: the sup is a   *)
(*                                 strip)                                    *)
(*   beal_jets_strip_disjoint f g  disjoint strips                           *)
(*   beal_jets_strip_clip b ph     construct from a window profile,          *)
(*                                 enforcing the energy budget (_CLIP: a     *)
(*                                 strip)                                    *)
(*   beal_jets_strip_rect b D t    rectangle on a band, with clipping        *)
(*                                 (_RECT: a strip)                          *)
(*   beal_jets_strip_cool g t      decrease height by t (_COOL: a strip)     *)
(*   beal_jets_strip_tilt g t      decrease energy by t (_TILT: a strip)     *)
(*   beal_jets_strip_cut g D       the restriction to a band (_CUT: a strip) *)
(*   beal_jets_strip_simple p g    supported on a fundamental period         *)
(*   beal_jets_strip_period p l    the band from l to p * l (_PERIOD)        *)
(* Lowering a strip has no constant: the lowered strip is the function ph    *)
(* itself, and BEAL_JETS_STRIP_LOWER says that it is a strip.                *)
(*                                                                           *)
(* Encoding (Beal/beal_jet_bounds_frame.ml).                                 *)
(* - A strip is its function: g:real->real with beal_jets_strip b g, and     *)
(*   equality of strips is equality of functions. So the operations are      *)
(*   lambda terms that do not need the budget (sup, inf, bot, cool, tilt,    *)
(*   cut) or need its energy only (clip, rect), and each but inf has a       *)
(*   statement that its value is a strip. The order is beal_jets_strip_le    *)
(*   (pointwise); sup and inf are the pointwise max and min.                 *)
(* - beal_jets_strip_disjoint f g is disjointness in a lattice with bot,     *)
(*   defined by the form: f inf g <= bot, which needs no quantifier over     *)
(*   strips and no budget; BEAL_JETS_STRIP_DISJOINT_IFF gives the pointwise  *)
(*   form.                                                                   *)
(* - BEAL_JETS_STRIP_LOWER: a function ph with three conditions (measurable, *)
(*   between 0 and a strip g on the positive reals, 0 elsewhere) is a strip; *)
(*   cool, tilt, cut and the reflection are lambda terms. Measurability is   *)
(*   real_measurable_on (:real); the indicator of the band in                *)
(*   beal_jets_strip_cut is a conditional on membership in beal_band_set D.  *)
(* - A prime is p:num with prime p; a budget is b:beal_budget, with          *)
(*   beal_jets_budget p b where the validity of the budget is used           *)
(*   (BEAL_JETS_STRIP_BOT, _CLIP, _RECT, _REFLECT, _LE_RECT, _RECT_FLAT,     *)
(*   _INDUCTION_SIMPLE).                                                     *)
(* - r in a band D is r IN beal_band_set D; the order of bands is            *)
(*   beal_band_le; disjointness of the sets of two bands is DISJOINT.        *)
(*   beal_jets_strip_period p l is beal_band_mk l (&p * l), meaningful for a *)
(*   prime p and &0 < l (BEAL_JETS_STRIP_PERIOD: its ends, and that it is a  *)
(*   period).                                                                *)
(* - Area and integrals: Beal/beal_jet_bounds_frame.ml                       *)
(*   (beal_jets_strip_area); integrability against beal_prof_log_haar is     *)
(*   beal_meas_integrable_on beal_prof_log_haar (:real) g.                   *)
(* - Typing: beal_jets_strip b for the strips of which a condition is used   *)
(*   (nonnegativity, off, the window); statements that are pointwise facts   *)
(*   about functions have no such hypothesis (BEAL_JETS_STRIP_ON_MONO,       *)
(*   _CEIL_MONO, _LOW_MONO, _FLAT_OF_MEM, the laws of the order,             *)
(*   _CLIP_APPLY, _CLIP_OF_LOW, _COOL_APPLY, _TILT_APPLY, _CUT_ON).          *)
(* - BEAL_JETS_STRIP_INDUCTION_SIMPLE: the property is a predicate on        *)
(*   functions, used on strips; base and step are assumed for strips only.   *)
(* - BEAL_JETS_STRIP_REFLECT: the existential says that f and the blend h    *)
(*   are strips.                                                             *)
(* Inputs: Beal/beal_jet_bounds_frame.ml (budgets, strips,                   *)
(* beal_jets_strip_flat, beal_jets_strip_low, beal_jets_strip_chord, the     *)
(* area, periods; through it Beal/beal_profile_band.ml, Beal/beal_band.ml    *)
(* and the measure library).                                                 *)
(* The proofs. Measurability of the operations is from                       *)
(* Multivariate/realanalysis.ml (REAL_MEASURABLE_ON_MAX, _MIN, _SUB, _LMUL,  *)
(* _RMUL, _CASES, _RESTRICT) and BEAL_PROF_MEASURABLE_DIV; the area          *)
(* statements are the linearity and the congruence almost everywhere of      *)
(* Beal/beal_lib_meas.ml with BEAL_PROF_LOG_HAAR_AE_POS. A lemma:            *)
(* BEAL_JB_STRIP_AREA_CONGR (two functions that agree on the positive reals  *)
(* are integrable together against beal_prof_log_haar and have the same      *)
(* area).                                                                    *)
(* Arithmetic priority: real. The natural-number binder p is annotated or    *)
(* fixed by prime p.                                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 65 of the 77 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_frame.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Primes and periods.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_PRIME_GT = prove
 (`!p. prime p ==> &1 < &p`,
  ASM_SMT_TAC[PRIME_GE_2]);;

let BEAL_JETS_LOG_PRIME_POS = prove
 (`!p. prime p ==> &0 < log(&p)`,
  ASM_SMT_TAC[LOG_POS_LT; BEAL_JETS_PRIME_GT]);;

let BEAL_JETS_PERIOD_LEN = prove
 (`!(p:num) D. beal_jets_period p D ==> beal_band_len D = log(&p)`,
  REWRITE_TAC[beal_jets_period; beal_band_len] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Strips as functions.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_STRIP_EXT_POS = prove
 (`!b f g. beal_jets_strip b f /\ beal_jets_strip b g /\
           (!r. &0 < r ==> f r = g r)
           ==> f = g`,
  ASM_SMT_TAC[beal_jets_strip; FUN_EQ_THM]);;

let BEAL_JETS_STRIP_NONNEG = prove
 (`!b g r. beal_jets_strip b g ==> &0 <= g r`,
  ASM_SMT_TAC[beal_jets_strip; beal_prof_window; beal_prof_radial]);;

let BEAL_JETS_STRIP_MEASURABLE = prove
 (`!b g. beal_jets_strip b g ==> g real_measurable_on (:real)`,
  SIMP_TAC[beal_jets_strip; beal_prof_window; beal_prof_radial]);;

(* ------------------------------------------------------------------------- *)
(* Support and energy.                                                       *)
(* ------------------------------------------------------------------------- *)

(* Supported on a band *)
let beal_jets_strip_on = new_definition
 `beal_jets_strip_on (g:real->real) (D:beal_band) <=>
    !r. ~(r IN beal_band_set D) ==> g r = &0`;;

let BEAL_JETS_STRIP_ON_OF_POS = prove
 (`!b g D. beal_jets_strip b g /\
           (!r. &0 < r /\ ~(r IN beal_band_set D) ==> g r = &0)
           ==> beal_jets_strip_on g D`,
  ASM_SMT_TAC[beal_jets_strip_on; beal_jets_strip]);;

let BEAL_JETS_STRIP_ON_MONO = prove
 (`!g D D'. beal_jets_strip_on g D /\ beal_band_le D D'
            ==> beal_jets_strip_on g D'`,
  REWRITE_TAC[beal_jets_strip_on; beal_band_le; SUBSET] THEN MESON_TAC[]);;

let BEAL_JETS_STRIP_EXISTS_ON = prove
 (`!b g. beal_jets_strip b g ==> ?D. beal_jets_strip_on g D`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PROF_WINDOW_BAND o
    MATCH_MP BEAL_JETS_STRIP_WIN) THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PROF_IS_BAND_COMPACT_RANGE) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_REAL_INTERVAL; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:real`; `u:real`] THEN STRIP_TAC THEN
  EXISTS_TAC `beal_band_mk l (u + &1)` THEN
  MATCH_MP_TAC BEAL_JETS_STRIP_ON_OF_POS THEN
  EXISTS_TAC `b:beal_budget` THEN ASM_SMT_TAC[BEAL_BAND_MK; BEAL_BAND_MEM_IFF]);;

(* Height bound *)
let beal_jets_strip_ceil = new_definition
 `beal_jets_strip_ceil (g:real->real) (t:real) <=>
    !r. &0 < r ==> g r <= t`;;

let BEAL_JETS_STRIP_CEIL_NONNEG = prove
 (`!b g t. beal_jets_strip b g /\ beal_jets_strip_ceil g t ==> &0 <= t`,
  ASM_SMT_TAC[BEAL_JETS_STRIP_NONNEG; beal_jets_strip_ceil; REAL_LT_01]);;

let BEAL_JETS_STRIP_CEIL_MONO = prove
 (`!g t u. beal_jets_strip_ceil g t /\ t <= u ==> beal_jets_strip_ceil g u`,
  REWRITE_TAC[beal_jets_strip_ceil] THEN MESON_TAC[REAL_LE_TRANS]);;

let BEAL_JETS_STRIP_LOW_MONO = prove
 (`!g E E'. beal_jets_strip_low g E /\ E <= E' ==> beal_jets_strip_low g E'`,
  REWRITE_TAC[beal_jets_strip_low] THEN MESON_TAC[REAL_LE_TRANS]);;

let BEAL_JETS_STRIP_ON_LOW = prove
 (`!b g D t. beal_jets_strip b g /\ beal_jets_strip_on g D /\
             beal_jets_strip_ceil g t
             ==> beal_jets_strip_low g (beal_band_hi D * t)`,
  ASM_SMT_TAC[beal_jets_strip_low; BEAL_BAND_HI_POS;
    REAL_LE_MUL2; BEAL_JETS_STRIP_NONNEG; beal_jets_strip_ceil;
    BEAL_BAND_MEM_IFF; beal_jets_strip_on; REAL_LE_MUL]);;

let BEAL_JETS_STRIP_FLAT_ON_BAND = prove
 (`!b g D t. beal_jets_strip b g /\ beal_jets_strip_flat g D t
             ==> beal_jets_strip_on g D`,
  ASM_SIMP_TAC[beal_jets_strip_flat; BEAL_JETS_STRIP_ON_OF_POS;
    BEAL_BAND_UP_OF_NOT_MEM]);;

let BEAL_JETS_STRIP_FLAT_OF_MEM = prove
 (`!g D t r. beal_jets_strip_flat g D t /\ r IN beal_band_set D ==> g r = t`,
  ASM_SMT_TAC[beal_jets_strip_flat; BEAL_BAND_MEM_POS; BEAL_BAND_UP_OF_MEM]);;

let BEAL_JETS_STRIP_FLAT_CEIL = prove
 (`!b g D t. beal_jets_strip b g /\ beal_jets_strip_flat g D t
             ==> beal_jets_strip_ceil g t`,
  ASM_SMT_TAC[beal_jets_strip_flat; beal_jets_strip_ceil; BEAL_BAND_UP]);;

(* ------------------------------------------------------------------------- *)
(* Lattice.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* The order of strips: the order of the functions *)
let beal_jets_strip_le = new_definition
 `beal_jets_strip_le (f:real->real) (g:real->real) <=> !r. f r <= g r`;;

(* it is reflexive and transitive *)
let BEAL_JETS_STRIP_LE_REFL = prove
 (`!f. beal_jets_strip_le f f`,
  REWRITE_TAC[beal_jets_strip_le; REAL_LE_REFL]);;

let BEAL_JETS_STRIP_LE_TRANS = prove
 (`!f g h. beal_jets_strip_le f g /\ beal_jets_strip_le g h
           ==> beal_jets_strip_le f h`,
  REWRITE_TAC[beal_jets_strip_le] THEN MESON_TAC[REAL_LE_TRANS]);;

let BEAL_JETS_STRIP_LE_OF_POS = prove
 (`!b f g. beal_jets_strip b f /\ beal_jets_strip b g /\
           (!r. &0 < r ==> f r <= g r)
           ==> beal_jets_strip_le f g`,
  ASM_SMT_TAC[beal_jets_strip; beal_jets_strip_le]);;

let BEAL_JETS_STRIP_ON_OF_LE = prove
 (`!b f g D. beal_jets_strip b f /\ beal_jets_strip_on g D /\
             beal_jets_strip_le f g
             ==> beal_jets_strip_on f D`,
  ASM_SMT_TAC[beal_jets_strip_on; beal_jets_strip_le; BEAL_JETS_STRIP_NONNEG]);;

(* The zero strip *)
let beal_jets_strip_bot = new_definition
 `beal_jets_strip_bot = \r:real. &0`;;

(* it is a strip *)
let BEAL_JETS_STRIP_BOT = prove
 (`!(p:num) b. beal_jets_budget p b ==> beal_jets_strip b beal_jets_strip_bot`,
  SIMP_TAC[beal_jets_budget; beal_jets_strip; beal_jets_strip_bot;
    BEAL_PROF_WINDOW_CONST; REAL_MUL_RZERO; REAL_LT_IMP_LE]);;

(* The sup of two strips *)
let beal_jets_strip_sup = new_definition
 `beal_jets_strip_sup (f:real->real) (g:real->real) = \r. max (f r) (g r)`;;

(* it is a strip *)
let BEAL_JETS_STRIP_SUP = prove
 (`!b f g. beal_jets_strip b f /\ beal_jets_strip b g
           ==> beal_jets_strip b (beal_jets_strip_sup f g)`,
  REWRITE_TAC[beal_jets_strip; beal_jets_strip_sup] THEN
  ASM_SMT_TAC[BEAL_PROF_WINDOW_SUP; real_max]);;

(* The inf of two strips *)
let beal_jets_strip_inf = new_definition
 `beal_jets_strip_inf (f:real->real) (g:real->real) = \r. min (f r) (g r)`;;

let BEAL_JETS_STRIP_SUP_APPLY = prove
 (`!f g r. beal_jets_strip_sup f g r = max (f r) (g r)`,
  REWRITE_TAC[beal_jets_strip_sup]);;

(* Disjoint strips: the inf is below bot (in a lattice the same as: every    *)
(* lower bound of both is below bot)                                         *)
let beal_jets_strip_disjoint = new_definition
 `beal_jets_strip_disjoint (f:real->real) (g:real->real) <=>
    beal_jets_strip_le (beal_jets_strip_inf f g) beal_jets_strip_bot`;;

let BEAL_JETS_STRIP_DISJOINT_IFF = prove
 (`!b f g. beal_jets_strip b f /\ beal_jets_strip b g
           ==> (beal_jets_strip_disjoint f g <=>
                !r. f r = &0 \/ g r = &0)`,
  ASM_SMT_TAC[beal_jets_strip_disjoint; beal_jets_strip_le; beal_jets_strip_inf;
    beal_jets_strip_bot; BEAL_JETS_STRIP_NONNEG]);;

let BEAL_JETS_STRIP_ON_DISJOINT = prove
 (`!b f g D D'.
        beal_jets_strip b f /\ beal_jets_strip b g /\
        beal_jets_strip_on f D /\ beal_jets_strip_on g D' /\
        DISJOINT (beal_band_set D) (beal_band_set D')
        ==> beal_jets_strip_disjoint f g`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_JETS_STRIP_DISJOINT_IFF] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_jets_strip_on]) THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Operations.                                                               *)
(* ------------------------------------------------------------------------- *)

(* Construct from a window profile, enforcing the energy budget              *)
let beal_jets_strip_clip = new_definition
 `beal_jets_strip_clip (b:beal_budget) (ph:real->real) =
    \r. if &0 < r then min (ph r) (beal_jets_budget_energy b / r) else &0`;;

(* it is a strip *)
let BEAL_JETS_STRIP_CLIP = prove
 (`!(p:num) b ph.
        beal_jets_budget p b /\ beal_prof_window (&0) ph
        ==> beal_jets_strip b (beal_jets_strip_clip b ph)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_POS) THEN
  REWRITE_TAC[beal_jets_strip; beal_jets_strip_clip] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PROF_WINDOW_OF_LE THEN EXISTS_TAC `ph:real->real` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_MEASURABLE_ON_CASES THEN
      ASM_SMT_TAC[BEAL_PROF_MEASURABLE_IOI; REAL_MEASURABLE_ON_CONST;
        REAL_MEASURABLE_ON_MIN; BEAL_PROF_MEASURABLE_DIV;
          BEAL_PROF_WINDOW_TO_RADIAL; BEAL_PROF_RADIAL_MEASURABLE];
      ASM_SMT_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_PROF_RADIAL_LE;
        REAL_LE_DIV];
      ASM_SMT_TAC[]];
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `r * beal_jets_budget_energy b / r` THEN ASM_SMT_TAC[REAL_LE_LMUL;
      REAL_DIV_LMUL];
    SIMP_TAC[GSYM REAL_NOT_LT]]);;

let BEAL_JETS_STRIP_CLIP_APPLY = prove
 (`!b ph r. &0 < r
            ==> beal_jets_strip_clip b ph r =
                min (ph r) (beal_jets_budget_energy b / r)`,
  SIMP_TAC[beal_jets_strip_clip]);;

let BEAL_JETS_STRIP_CLIP_OF_LOW = prove
 (`!b ph r. &0 < r /\ r * ph r <= beal_jets_budget_energy b
            ==> beal_jets_strip_clip b ph r = ph r`,
  ASM_REWRITE_TAC[beal_jets_strip_clip] THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ]);;

(* Rectangle on a band, with clipping *)
let beal_jets_strip_rect = new_definition
 `beal_jets_strip_rect (b:beal_budget) (D:beal_band) (t:real) =
    beal_jets_strip_clip b (beal_band_up D (&0) t)`;;

(* it is a strip *)
let BEAL_JETS_STRIP_RECT = prove
 (`!(p:num) b D t.
        beal_jets_budget p b ==> beal_jets_strip b (beal_jets_strip_rect b D t)`,
  ASM_SMT_TAC[beal_jets_strip_rect; BEAL_JETS_STRIP_CLIP; BEAL_BAND_WINDOW_UP]);;

let BEAL_JETS_STRIP_LE_RECT = prove
 (`!(p:num) b g D t.
        beal_jets_budget p b /\ beal_jets_strip b g /\ &0 <= t
        ==> (beal_jets_strip_le g (beal_jets_strip_rect b D t) <=>
             beal_jets_strip_on g D /\ beal_jets_strip_ceil g t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_POS) THEN
  EQ_TAC THENL
   [REWRITE_TAC[beal_jets_strip_le] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!r. &0 < r ==> g r <= beal_band_up D (&0) t r`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[beal_jets_strip_rect; BEAL_JETS_STRIP_CLIP_APPLY];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_STRIP_ON_OF_POS THEN
      EXISTS_TAC `b:beal_budget` THEN ASM_SMT_TAC[BEAL_BAND_UP_OF_NOT_MEM;
        BEAL_JETS_STRIP_NONNEG];
      REWRITE_TAC[beal_jets_strip_ceil] THEN
      X_GEN_TAC `r:real` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN
      ASM_REWRITE_TAC[BEAL_BAND_UP] THEN
      COND_CASES_TAC THEN ASM_REAL_ARITH_TAC];
    STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_STRIP_LE_OF_POS THEN
    EXISTS_TAC `b:beal_budget` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_JETS_STRIP_RECT];
      ALL_TAC] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[beal_jets_strip_rect; BEAL_JETS_STRIP_CLIP_APPLY;
      REAL_LE_MIN] THEN CONJ_TAC THENL
     [REWRITE_TAC[BEAL_BAND_UP] THEN COND_CASES_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[beal_jets_strip_ceil]) THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `t:real` THEN
        ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
        RULE_ASSUM_TAC(REWRITE_RULE[beal_jets_strip_on]) THEN
        ASM_SIMP_TAC[REAL_LE_REFL]];
      ASM_SMT_TAC[REAL_LE_RDIV_EQ; BEAL_JETS_STRIP_LOW]]]);;

let BEAL_JETS_STRIP_RECT_FLAT = prove
 (`!(p:num) b D t.
        beal_jets_budget p b /\ &0 <= t /\
        beal_band_hi D * t <= beal_jets_budget_energy b
        ==> beal_jets_strip_flat (beal_jets_strip_rect b D t) D t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_POS) THEN
  ASM_REWRITE_TAC[beal_jets_strip_flat; beal_jets_strip_rect] THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_JETS_STRIP_CLIP_OF_LOW THEN
  ASM_REWRITE_TAC[BEAL_BAND_UP] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 <= t ==> max (&0) t = t`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `beal_band_hi D * t` THEN
    ASM_SMT_TAC[REAL_LE_RMUL; BEAL_BAND_MEM_IFF];
    ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_LT_IMP_LE]]);;

(* Lower a strip measurably. The lowered strip is the function ph itself     *)
let BEAL_JETS_STRIP_LOWER = prove
 (`!b g ph.
        beal_jets_strip b g /\
        ph real_measurable_on (:real) /\
        (!r. &0 < r ==> &0 <= ph r /\ ph r <= g r) /\
        (!r. r <= &0 ==> ph r = &0)
        ==> beal_jets_strip b ph`,
  REWRITE_TAC[beal_jets_strip] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC BEAL_PROF_WINDOW_OF_LE THEN EXISTS_TAC `g:real->real` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `r * (g:real->real) r` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE];
    ASM_SIMP_TAC[]]);;

(* Decrease height by t (if positive) *)
let beal_jets_strip_cool = new_definition
 `beal_jets_strip_cool (g:real->real) (t:real) =
    \r. max (&0) (g r - max t (&0))`;;

(* it is a strip *)
let BEAL_JETS_STRIP_COOL = prove
 (`!b g t. beal_jets_strip b g ==> beal_jets_strip b (beal_jets_strip_cool g t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_STRIP_LOWER THEN
  EXISTS_TAC `g:real->real` THEN ASM_REWRITE_TAC[beal_jets_strip_cool] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_CONST;
     REAL_MEASURABLE_ON_SUB; BEAL_JETS_STRIP_MEASURABLE];
    ASM_SMT_TAC[BEAL_JETS_STRIP_NONNEG];
    ASM_SMT_TAC[BEAL_JETS_STRIP_OFF]]);;

let BEAL_JETS_STRIP_COOL_APPLY = prove
 (`!g t r. &0 <= t ==> beal_jets_strip_cool g t r = max (&0) (g r - t)`,
  SIMP_TAC[beal_jets_strip_cool; REAL_ARITH `&0 <= t ==> max t (&0) = t`]);;

(* Decrease energy by t (if positive) *)
let beal_jets_strip_tilt = new_definition
 `beal_jets_strip_tilt (g:real->real) (t:real) =
    \r. max (&0) (g r - max (t / r) (&0))`;;

(* it is a strip *)
let BEAL_JETS_STRIP_TILT = prove
 (`!b g t. beal_jets_strip b g ==> beal_jets_strip b (beal_jets_strip_tilt g t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_STRIP_LOWER THEN
  EXISTS_TAC `g:real->real` THEN ASM_REWRITE_TAC[beal_jets_strip_tilt] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_CONST;
     REAL_MEASURABLE_ON_SUB; BEAL_JETS_STRIP_MEASURABLE;
     BEAL_PROF_MEASURABLE_DIV];
    ASM_SMT_TAC[BEAL_JETS_STRIP_NONNEG];
    ASM_SMT_TAC[BEAL_JETS_STRIP_OFF]]);;

let BEAL_JETS_STRIP_TILT_APPLY = prove
 (`!g t r. &0 <= t /\ &0 < r
           ==> beal_jets_strip_tilt g t r = max (&0) (g r - t / r)`,
  REWRITE_TAC[beal_jets_strip_tilt] THEN
  ASM_SMT_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]);;

let BEAL_JETS_STRIP_TILT_LE = prove
 (`!b g t. beal_jets_strip b g
           ==> beal_jets_strip_le (beal_jets_strip_tilt g t) g`,
  ASM_SMT_TAC[beal_jets_strip_le; beal_jets_strip_tilt;
    BEAL_JETS_STRIP_NONNEG]);;

let BEAL_JETS_STRIP_TILT_ZERO = prove
 (`!b g. beal_jets_strip b g ==> beal_jets_strip_tilt g (&0) = g`,
  REWRITE_TAC[beal_jets_strip_tilt; FUN_EQ_THM; real_div; REAL_MUL_LZERO] THEN
  ASM_SMT_TAC[BEAL_JETS_STRIP_NONNEG]);;

let BEAL_JETS_STRIP_TILT_EQ_BOT = prove
 (`!b g t. beal_jets_strip b g /\ beal_jets_strip_low g t
           ==> beal_jets_strip_tilt g t = beal_jets_strip_bot`,
  ASM_SMT_TAC[beal_jets_strip_low; FUN_EQ_THM; beal_jets_strip_bot;
    REAL_LE_RDIV_EQ;
    beal_jets_strip_tilt; BEAL_JETS_STRIP_OFF]);;

(* ------------------------------------------------------------------------- *)
(* Partitions.                                                               *)
(* ------------------------------------------------------------------------- *)

(* The restriction to a band *)
let beal_jets_strip_cut = new_definition
 `beal_jets_strip_cut (g:real->real) (D:beal_band) =
    \r. if r IN beal_band_set D then g r else &0`;;

(* it is a strip *)
let BEAL_JETS_STRIP_CUT = prove
 (`!b g D. beal_jets_strip b g ==> beal_jets_strip b (beal_jets_strip_cut g D)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_JETS_STRIP_LOWER THEN
  EXISTS_TAC `g:real->real` THEN ASM_SMT_TAC[beal_jets_strip_cut;
    REAL_MEASURABLE_ON_RESTRICT; BEAL_BAND_MEASURABLE_SET;
    BEAL_JETS_STRIP_MEASURABLE; BEAL_JETS_STRIP_NONNEG; BEAL_BAND_MEM_POS]);;

let BEAL_JETS_STRIP_CUT_ON = prove
 (`!g D. beal_jets_strip_on (beal_jets_strip_cut g D) D`,
  SIMP_TAC[beal_jets_strip_on; beal_jets_strip_cut]);;

(* Supported on a fundamental period *)
let beal_jets_strip_simple = new_definition
 `beal_jets_strip_simple (p:num) (g:real->real) <=>
    ?D. beal_jets_period p D /\ beal_jets_strip_on g D`;;

(* The band from l to p * l *)
let beal_jets_strip_period = new_definition
 `beal_jets_strip_period (p:num) (l:real) = beal_band_mk l (&p * l)`;;

(* its ends, and it is a period *)
let BEAL_JETS_STRIP_PERIOD = prove
 (`!p l. prime p /\ &0 < l
         ==> beal_band_lo (beal_jets_strip_period p l) = l /\
             beal_band_hi (beal_jets_strip_period p l) = &p * l /\
             beal_jets_period p (beal_jets_strip_period p l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  MP_TAC(SPECL [`l:real`; `&p * l`] BEAL_BAND_MK) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < (p - &1) * l ==> l < p * l`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[beal_jets_strip_period; beal_jets_period]]);;

let BEAL_JETS_STRIP_ON_SIMPLE = prove
 (`!p g D. prime p /\ beal_jets_strip_on g D /\
           beal_band_hi D <= &p * beal_band_lo D
           ==> beal_jets_strip_simple p g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_jets_strip_simple] THEN
  EXISTS_TAC `beal_jets_strip_period p (beal_band_lo D)` THEN
  MP_TAC(SPECL [`p:num`; `beal_band_lo D`] BEAL_JETS_STRIP_PERIOD) THEN
  ASM_REWRITE_TAC[BEAL_BAND_POS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_JETS_STRIP_ON_MONO THEN EXISTS_TAC `D:beal_band` THEN
  ASM_REWRITE_TAC[BEAL_BAND_LE_IFF; REAL_LE_REFL]);;

(* Reduce a property respecting disjoint joins to simple support             *)
let BEAL_JETS_STRIP_INDUCTION_SIMPLE = prove
 (`!(p:num) b (motive:(real->real)->bool).
        prime p /\ beal_jets_budget p b /\
        (!g. beal_jets_strip b g /\ beal_jets_strip_simple p g ==> motive g) /\
        (!f g. beal_jets_strip b f /\ beal_jets_strip b g /\
               beal_jets_strip_disjoint f g /\ motive f /\ motive g
               ==> motive (beal_jets_strip_sup f g))
        ==> !g. beal_jets_strip b g ==> motive g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "base") (LABEL_TAC "step")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRIME_GT) THEN
  SUBGOAL_THEN
   `!n D g. beal_jets_strip b g /\ beal_jets_strip_on g D /\
            beal_band_hi D < &p pow n * beal_band_lo D
            ==> (motive:(real->real)->bool) g`
  (LABEL_TAC "main") THENL
   [MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_BAND_LT];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
    MAP_EVERY X_GEN_TAC [`D:beal_band`; `g:real->real`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `beal_band_hi D <= &p * beal_band_lo D` THENL
     [ASM_SMT_TAC[BEAL_JETS_STRIP_ON_SIMPLE];
      ALL_TAC] THEN
    MP_TAC(SPEC `D:beal_band` BEAL_BAND_POS) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `beal_band_lo D`] BEAL_JETS_STRIP_PERIOD) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `A = beal_jets_strip_period p (beal_band_lo D)` THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`&p * beal_band_lo D`; `beal_band_hi D`] BEAL_BAND_MK) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[REAL_LT_MUL];
      ALL_TAC] THEN
    ABBREV_TAC `B = beal_band_mk (&p * beal_band_lo D) (beal_band_hi D)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `g = beal_jets_strip_sup (beal_jets_strip_cut g A)
                              (beal_jets_strip_cut g B)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_jets_strip_sup; beal_jets_strip_cut;
                  BEAL_BAND_MEM_IFF] THEN
      X_GEN_TAC `x:real` THEN
      MP_TAC(SPECL [`b:beal_budget`; `g:real->real`; `x:real`]
        BEAL_JETS_STRIP_NONNEG) THEN
      ASM_SMT_TAC[beal_jets_strip_on; BEAL_BAND_MEM_IFF];
      ALL_TAC] THEN
    USE_THEN "step" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[BEAL_JETS_STRIP_CUT] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_STRIP_ON_DISJOINT THEN
      MAP_EVERY EXISTS_TAC [`b:beal_budget`; `A:beal_band`; `B:beal_band`] THEN
      ASM_SIMP_TAC[BEAL_JETS_STRIP_CUT; BEAL_JETS_STRIP_CUT_ON] THEN
      ASM_SMT_TAC[DISJOINT; BEAL_BAND_MEM_IFF];
      USE_THEN "base" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[BEAL_JETS_STRIP_CUT; beal_jets_strip_simple] THEN
      EXISTS_TAC `A:beal_band` THEN
      ASM_REWRITE_TAC[BEAL_JETS_STRIP_CUT_ON];
      USE_THEN "ih" MATCH_MP_TAC THEN EXISTS_TAC `B:beal_band` THEN
      ASM_SIMP_TAC[BEAL_JETS_STRIP_CUT; BEAL_JETS_STRIP_CUT_ON] THEN
      ASM_SMT_TAC[real_pow]];
    ALL_TAC] THEN
  X_GEN_TAC `g:real->real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `D:beal_band` o
    MATCH_MP BEAL_JETS_STRIP_EXISTS_ON) THEN
  MP_TAC(SPECL [`&p`; `beal_band_hi D / beal_band_lo D`] REAL_ARCH_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  USE_THEN "main" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `D:beal_band`] THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN SIMP_TAC[REAL_LT_LDIV_EQ; BEAL_BAND_POS]);;

(* ------------------------------------------------------------------------- *)
(* Area.                                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_JETS_STRIP_INTEGRAL = prove
 (`!b g. beal_jets_strip b g
         ==> beal_meas_integrable_on beal_prof_log_haar (:real) g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PROF_WINDOW_LOG_INTEGRABLE o
    MATCH_MP BEAL_JETS_STRIP_WIN) THEN
  REWRITE_TAC[REAL_SUB_RZERO; ETA_AX]);;

let BEAL_JETS_STRIP_AREA_BOT = prove
 (`beal_jets_strip_area beal_jets_strip_bot = &0`,
  REWRITE_TAC[beal_jets_strip_area; beal_jets_strip_bot;
              BEAL_MEAS_INTEGRAL_CONST; REAL_MUL_RZERO]);;

(* functions that agree on the positive reals: integrable together against  *)
(* beal_prof_log_haar, with the same area (BEAL_PROF_LOG_HAAR_AE_POS)       *)
let BEAL_JB_STRIP_AREA_CONGR = prove
 (`!f g. (!r. &0 < r ==> f r = g r)
         ==> (beal_meas_integrable_on beal_prof_log_haar (:real) f <=>
              beal_meas_integrable_on beal_prof_log_haar (:real) g) /\
             beal_jets_strip_area f = beal_jets_strip_area g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[beal_jets_strip_area] THEN
  MATCH_MP_TAC BEAL_MEAS_INTEGRAL_CONGR_AE THEN
  MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN EXISTS_TAC `\r:real. &0 < r` THEN
  ASM_SIMP_TAC[BEAL_PROF_LOG_HAAR_AE_POS]);;

let BEAL_JETS_STRIP_CHORD_AREA = prove
 (`!b t f g h.
        beal_jets_strip b f /\ beal_jets_strip b g /\ beal_jets_strip b h /\
        beal_jets_strip_chord t f g h
        ==> beal_jets_strip_area h =
            (&1 - t) * beal_jets_strip_area f + t * beal_jets_strip_area g`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[beal_jets_strip_chord]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JB_STRIP_AREA_CONGR) THEN
  ASM_SIMP_TAC[beal_jets_strip_area; BEAL_MEAS_INTEGRAL_ADD;
    BEAL_MEAS_INTEGRAL_CMUL; BEAL_MEAS_INTEGRABLE_CMUL;
    BEAL_JETS_STRIP_INTEGRAL]);;

let BEAL_JETS_STRIP_FLAT_AREA = prove
 (`!b g D t. beal_jets_strip b g /\ beal_jets_strip_flat g D t
             ==> beal_jets_strip_area g = beal_band_len D * t`,
  REWRITE_TAC[beal_jets_strip_flat] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_JB_STRIP_AREA_CONGR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL [`D:beal_band`; `&0`; `t:real`] BEAL_BAND_INTEGRAL_UP) THEN
  REWRITE_TAC[REAL_SUB_RZERO; ETA_AX; beal_jets_strip_area] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC);;

let BEAL_JETS_STRIP_AREA_SUP = prove
 (`!b f g. beal_jets_strip b f /\ beal_jets_strip b g /\
           beal_jets_strip_disjoint f g
           ==> beal_jets_strip_area (beal_jets_strip_sup f g) =
               beal_jets_strip_area f + beal_jets_strip_area g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_STRIP_DISJOINT_IFF) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `beal_jets_strip_sup f g = \r. f r + g r` SUBST1_TAC THENL
   [REWRITE_TAC[beal_jets_strip_sup; FUN_EQ_THM] THEN
    ASM_SMT_TAC[BEAL_JETS_STRIP_NONNEG];
    ASM_SMT_TAC[beal_jets_strip_area; BEAL_MEAS_INTEGRAL_ADD;
      BEAL_JETS_STRIP_INTEGRAL]]);;

(* ------------------------------------------------------------------------- *)
(* Interpolating with a complement.                                          *)
(* ------------------------------------------------------------------------- *)

(* Blend to a tiny rectangle *)
let BEAL_JETS_STRIP_REFLECT = prove
 (`!(p:num) b g D E.
        beal_jets_budget p b /\ beal_jets_strip b g /\
        beal_jets_strip_on g D /\ &0 < E
        ==> ?f h t u.
                beal_jets_strip b f /\ beal_jets_strip b h /\
                beal_jets_strip_on f D /\ &0 < t /\
                beal_jets_strip_chord t f g h /\
                beal_jets_strip_flat h D u /\ beal_jets_strip_low h E`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_BUDGET_POS) THEN
  MP_TAC(SPEC `D:beal_band` BEAL_BAND_HI_POS) THEN DISCH_TAC THEN
  ABBREV_TAC `v = min E (beal_jets_budget_energy b) / beal_band_hi D` THEN
  SUBGOAL_THEN
   `&0 < v /\ beal_band_hi D * v <= E /\
    beal_band_hi D * v <= beal_jets_budget_energy b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_DIV_LMUL; REAL_LT_DIV];
    ALL_TAC] THEN
  ABBREV_TAC `rr = beal_jets_strip_rect b D v` THEN
  SUBGOAL_THEN `beal_jets_strip b rr /\ beal_jets_strip_flat rr D v`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_STRIP_RECT; BEAL_JETS_STRIP_RECT_FLAT];
    ALL_TAC] THEN
  SUBGOAL_THEN `?M. !r. &0 < r ==> (g:real->real) r <= M`
  (X_CHOOSE_TAC `M:real`) THENL
   [ASM_MESON_TAC[BEAL_PROF_RADIAL_BDD; BEAL_PROF_WINDOW_TO_RADIAL;
                  BEAL_JETS_STRIP_WIN];
    ALL_TAC] THEN
  ABBREV_TAC `a = v / max M (&1)` THEN
  SUBGOAL_THEN `&0 < a /\ a * max M (&1) = v` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_DIV_RMUL; REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + a` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 <= (rr:real->real) x /\ &0 <= (g:real->real) x`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_JETS_STRIP_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN `beal_jets_strip_on rr D` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_JETS_STRIP_FLAT_ON_BAND]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. ~(x IN beal_band_set D)
                    ==> (rr:real->real) x = &0 /\ (g:real->real) x = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_jets_strip_on]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x <= &0
                    ==> (rr:real->real) x = &0 /\ (g:real->real) x = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_STRIP_OFF]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 < x ==> a * g x <= rr x` ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    ASM_CASES_TAC `x IN beal_band_set D` THENL
     [MP_TAC(SPECL [`rr:real->real`; `D:beal_band`; `v:real`; `x:real`]
        BEAL_JETS_STRIP_FLAT_OF_MEM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_THEN `a * max M (&1) = v` (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `M:real` THEN
      ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. &0 <= y ==> &0 <= y / (&1 + a) /\ y / (&1 + a) <= y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= y * a ==> y <= y * (&1 + a)`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\x:real. rr x - a * g x`; `\x:real. rr x / (&1 + a)`;
    `a / (&1 + a)`; `v / (&1 + a)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_JETS_STRIP_LOWER THEN EXISTS_TAC `rr:real->real` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_MEASURABLE_ON_SUB; BEAL_JETS_STRIP_MEASURABLE;
       REAL_MEASURABLE_ON_LMUL];
      ASM_SMT_TAC[REAL_LE_MUL];
      ASM_SMT_TAC[]];
    MATCH_MP_TAC BEAL_JETS_STRIP_LOWER THEN EXISTS_TAC `rr:real->real` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[real_div; REAL_MEASURABLE_ON_RMUL;
      BEAL_JETS_STRIP_MEASURABLE; REAL_MUL_LZERO];
    ASM_SMT_TAC[beal_jets_strip_on];
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[beal_jets_strip_chord; IN_REAL_INTERVAL; REAL_LT_IMP_LE;
      REAL_LE_LDIV_EQ] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < &1 + a` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[beal_jets_strip_flat; REAL_LT_IMP_LE] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    UNDISCH_TAC `beal_jets_strip_flat rr D v` THEN
    REWRITE_TAC[beal_jets_strip_flat] THEN
    DISCH_THEN(MP_TAC o SPEC `x:real` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[BEAL_BAND_UP] THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
      REWRITE_TAC[real_div; REAL_MUL_LZERO]];
    REWRITE_TAC[beal_jets_strip_low] THEN X_GEN_TAC `x:real` THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`b:beal_budget`; `rr:real->real`; `D:beal_band`; `v:real`]
      BEAL_JETS_STRIP_ON_LOW) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_JETS_STRIP_FLAT_CEIL];
      ALL_TAC] THEN
    REWRITE_TAC[beal_jets_strip_low] THEN
    DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
    SUBGOAL_THEN `x * (rr:real->real) x / (&1 + a) <= x * rr x` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC]]);;

type_invention_error := false;;
