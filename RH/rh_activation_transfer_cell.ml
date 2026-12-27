(* ========================================================================= *)
(* Localizing in cut arrangements. A momentum fits a sign cell s of the cut  *)
(* arrangement C; a signal is localized to s when a nonnegative,             *)
(* high-sided convex profile is tapped on it (and its constant terms vanish  *)
(* off the central cell); a resolution of x is a sum of pieces localized to  *)
(* the cells. Resolved signals split along every cut, their pieces have      *)
(* smaller spectra, and they satisfy the approximate product axiom.          *)
(*                                                                           *)
(*   rh_transfer_fits C s P              the momentum P fits the cell s      *)
(*   RH_TRANSFER_FITS_UNIQUE, _FITS_ZERO, _FITS_CLOSE,                       *)
(*   RH_TRANSFER_CONV_BOUND                                                  *)
(*   rh_transfer_localized r TT H C s x  the signal x is localized to s      *)
(*   RH_TRANSFER_LOCALIZED_EMBEDS, _TAPS, _FITS, _HIGH_TAP, _LOCATE          *)
(*   rh_transfer_resolution r TT H C x u u is a resolution of x              *)
(*   RH_TRANSFER_RESOLUTION_EMBEDS, _SPLIT, _SPECTRUM, _PRODUCT              *)
(*                                                                           *)
(* Encoding (RH/rh_activation_transfer_gap.ml,                               *)
(* RH/rh_activation_transfer_compactness.ml,                                 *)
(* RH/rh_pressure_bose_tap_pl.ml).                                           *)
(*  - A cut arrangement is a set C of pairs c:real^2#real (c = (u,b) with    *)
(*    u = FST c and b = SND c) with FINITE C and rh_transfer_cut c (0 < b)   *)
(*    for c IN C, as in RH/rh_activation_transfer_compactness.ml; a sign     *)
(*    cell is a subset s of C (s SUBSET C where needed); the sum over the    *)
(*    cells is ring_sum over the set of the subsets of C, and a set of       *)
(*    cells is a set of subsets of C; closeness is rh_transfer_close, and    *)
(*    that X is the sum of Y and Z is rh_momentum_sums_to X Y Z.             *)
(*  - 0 <= f for a piecewise affine function f (type pl) is                  *)
(*    rh_pl_le (rh_pl_const (&0)) f; the convolution of f and g is           *)
(*    rh_pl_conv f g; that f is tapped on x is rh_bose_tapped r TT x f;      *)
(*    the constant term of x l is x l monomial_1 (for l in the labels).      *)
(*  - rh_transfer_localized and rh_transfer_resolution are predicates        *)
(*    whose first conjunct is the typing of the signals (in the signal       *)
(*    ring rh_bose_signals r TT), then the conditions.                       *)
(*  - Gap data and spectra as in RH/rh_activation_transfer_gap.ml; the       *)
(*    lemmas through the spectra of a gap assume field k, pr a ring          *)
(*    homomorphism, rh_bose r TT and rh_transfer_gap r k pr g.               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_tap_pl.ml";;
needs "RH/rh_activation_transfer_gap.ml";;
needs "RH/rh_activation_transfer_compactness.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sign cells.                                                               *)
(* ------------------------------------------------------------------------- *)

let rh_transfer_fits = new_definition
 `rh_transfer_fits (C:(real^2#real)->bool) (s:(real^2#real)->bool)
                   (P:momentum) <=>
    !c. c IN C
        ==> (if c IN s
             then lib_ereal_lt (lib_ereal (SND c)) (rh_momentum_coord P (FST c))
             else lib_ereal_lt (rh_momentum_coord P (FST c)) (lib_ereal (SND c)))`;;

let RH_TRANSFER_FITS_UNIQUE = prove
 (`!(C:(real^2#real)->bool) s t P.
        s SUBSET C /\ t SUBSET C /\
        rh_transfer_fits C s P /\ rh_transfer_fits C t P
        ==> s = t`,
  REWRITE_TAC[rh_transfer_fits] THEN ASM_SMT_TAC[LIB_EREAL_UNIT_LT]);;

let RH_TRANSFER_FITS_ZERO = prove
 (`!(C:(real^2#real)->bool).
        (!c. c IN C ==> rh_transfer_cut c)
        ==> rh_transfer_fits C {} rh_momentum_zero`,
  REWRITE_TAC[rh_transfer_fits; rh_transfer_cut; NOT_IN_EMPTY;
              RH_MOMENTUM_ZERO_COORD; LIB_EREAL_LT]);;

let RH_TRANSFER_FITS_CLOSE = prove
 (`!(C:(real^2#real)->bool) s P Q.
        rh_transfer_fits C s P /\ rh_transfer_fits C s Q
        ==> rh_transfer_close C P Q`,
  REWRITE_TAC[rh_transfer_fits; rh_transfer_close] THEN ASM_SMT_TAC[LIB_EREAL_LT_IMP_LE]);;

let RH_TRANSFER_CELL_CLOSED_LE = prove
 (`!(top:A topology) (h1:A->lib_ereal) h2.
        continuous_map (top,lib_ereal_topology) h1 /\
        continuous_map (top,lib_ereal_topology) h2
        ==> closed_in top {x | x IN topspace top /\ lib_ereal_le (h1 x) (h2 x)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[closed_in] THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace top DIFF
    {x | x IN topspace top /\ lib_ereal_le ((h1:A->lib_ereal) x) (h2 x)} =
    {x | x IN topspace top /\ lib_ereal_unit (h2 x) < lib_ereal_unit (h1 x)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM; LIB_EREAL_UNIT;
      TAUT `(a /\ ~(a /\ b)) <=> a /\ ~b`; REAL_NOT_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_REAL_LT THEN ASM_SMT_TAC[o_DEF; CONTINUOUS_MAP_COMPOSE;
    RH_TRANSFER_GAP_CONTINUOUS_UNIT]);;

let RH_TRANSFER_CELL_CONTINUOUS_EVAL_PROJ = prove
 (`!h:pl.
     continuous_map
       (prod_topology rh_momentum_topology
          (prod_topology rh_momentum_topology rh_momentum_topology),
        lib_ereal_topology)
       (\q:momentum#momentum#momentum. rh_pl_eval h (FST q)) /\
     continuous_map
       (prod_topology rh_momentum_topology
          (prod_topology rh_momentum_topology rh_momentum_topology),
        lib_ereal_topology)
       (\q:momentum#momentum#momentum. rh_pl_eval h (FST(SND q))) /\
     continuous_map
       (prod_topology rh_momentum_topology
          (prod_topology rh_momentum_topology rh_momentum_topology),
        lib_ereal_topology)
       (\q:momentum#momentum#momentum. rh_pl_eval h (SND(SND q)))`,
  ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; RH_MOMENTUM_CUBE_PROJ; RH_PL_CONTINUOUS_EVAL; o_DEF]);;

let RH_TRANSFER_CONV_BOUND = prove
 (`!(f:pl) (g:pl) (P:momentum).
        rh_pl_le (rh_pl_const (&0)) f /\ rh_pl_le (rh_pl_const (&0)) g
        ==> ?X Y. rh_momentum_sums_to X Y P /\
                  lib_ereal_le (rh_pl_eval f X) (rh_pl_eval (rh_pl_conv f g) P) /\
                  lib_ereal_le (rh_pl_eval g Y) (rh_pl_eval (rh_pl_conv f g) P)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `cube = prod_topology rh_momentum_topology
             (prod_topology rh_momentum_topology rh_momentum_topology)` THEN
  ABBREV_TAC
   `S = {q:momentum#momentum#momentum |
           rh_momentum_sums_to (FST q) (FST(SND q)) (SND(SND q))} INTER
        {q | q IN topspace cube /\
             lib_ereal_le (rh_pl_eval f (FST q))
                          (rh_pl_eval (rh_pl_conv f g) (SND(SND q)))} INTER
        {q | q IN topspace cube /\
             lib_ereal_le (rh_pl_eval g (FST(SND q)))
                          (rh_pl_eval (rh_pl_conv f g) (SND(SND q)))}` THEN
  SUBGOAL_THEN
   `closed_in rh_momentum_topology
      (IMAGE (\q:momentum#momentum#momentum. SND(SND q)) S)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_IMP_CLOSED_IN; RH_MOMENTUM_HAUSDORFF_SPACE; IMAGE_COMPACT_IN;
      CLOSED_IN_COMPACT_SPACE; COMPACT_SPACE_PROD_TOPOLOGY; RH_MOMENTUM_COMPACT_SPACE;
      RH_MOMENTUM_CUBE_PROJ; CLOSED_IN_INTER; RH_MOMENTUM_IS_CLOSED_SUMS_TO;
      RH_TRANSFER_CELL_CLOSED_LE; RH_TRANSFER_CELL_CONTINUOUS_EVAL_PROJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE rh_momentum_of (:real^2) SUBSET
    IMAGE (\q:momentum#momentum#momentum. SND(SND q)) S`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `p:real^2` THEN
    MP_TAC(ISPECL [`f:pl`; `g:pl`; `p:real^2`] RH_PL_FINITE_CONV_ATTAIN) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RH_PL_FINITE_CONV_OF_NONNEG THEN
      ASM_REWRITE_TAC[GSYM RH_PL_CONST_ZERO];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real^2` (X_CHOOSE_THEN `b:real^2`
      STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(rh_momentum_of a,rh_momentum_of b,rh_momentum_of p)` THEN
    EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[RH_MOMENTUM_CUBE_TOPSPACE; RH_PL_EVAL_OF;
      LIB_EREAL_LE; RH_MOMENTUM_SUMS_TO_OF; rh_pl_le; RH_PL_CONST_APPLY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_momentum_topology`; `IMAGE rh_momentum_of (:real^2)`;
                 `IMAGE (\q:momentum#momentum#momentum. SND(SND q)) S`]
         CLOSURE_OF_MINIMAL) THEN
  ASM_REWRITE_TAC[RH_MOMENTUM_DENSE_RANGE_OF; SUBSET; IN_UNIV; IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Localized signals.                                                        *)
(* ------------------------------------------------------------------------- *)

let rh_transfer_localized = new_definition
 `rh_transfer_localized (r:R ring) (TT:(R)rh_bose) (H:real)
                        (C:(real^2#real)->bool) (s:(real^2#real)->bool)
                        (x:idx->(idx->num)->R) <=>
    x IN ring_carrier (rh_bose_signals r TT) /\
    (?f. rh_bose_tapped r TT x f /\ rh_pl_le (rh_pl_const (&0)) f /\
         !P. lib_ereal_le (rh_pl_eval f P) (lib_ereal H)
             ==> rh_transfer_fits C s P) /\
    (~(s = {}) ==> !l. l IN rh_bose_l TT ==> x l monomial_1 = ring_0 r)`;;

let RH_TRANSFER_CELL_RENAME_HOM = prove
 (`!(r:R ring) (TT:(R)rh_bose) UU e.
        rh_bose_embeds r TT UU e
        ==> ring_homomorphism (rh_bose_signals r TT,rh_bose_signals r UU)
                              (rh_signal_rename r (rh_bose_l TT) e)`,
  ASM_SMT_TAC[rh_bose_embeds; rh_bose_signals; RH_SIGNAL_RENAME]);;

let RH_TRANSFER_CELL_RENAME_IN = prove
 (`!(r:R ring) (TT:(R)rh_bose) UU e x.
        rh_bose_embeds r TT UU e /\ x IN ring_carrier (rh_bose_signals r TT)
        ==> rh_signal_rename r (rh_bose_l TT) e x IN
            ring_carrier (rh_bose_signals r UU)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_TRANSFER_CELL_RENAME_HOM) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let RH_TRANSFER_CELL_MV_RENAME_ONE = prove
 (`!(r:R ring) (f:X->Y) p.
        p monomial_1 IN ring_carrier r
        ==> rh_mv_rename r f p monomial_1 = p monomial_1`,
  MATCH_ACCEPT_TAC RH_BOSE_SB_RENAME_CONST_TERM);;

let RH_TRANSFER_LOCALIZED_EMBEDS = prove
 (`!(r:R ring) (TT:(R)rh_bose) UU e H C s x.
        rh_bose r TT /\ rh_bose r UU /\ rh_bose_embeds r TT UU e /\
        rh_transfer_localized r TT H C s x
        ==> rh_transfer_localized r UU H C s
              (rh_signal_rename r (rh_bose_l TT) e x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_transfer_localized] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_TRANSFER_CELL_RENAME_IN THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `f:pl` THEN ASM_SMT_TAC[RH_BOSE_EMBEDS_TAPPED];
    DISCH_TAC THEN X_GEN_TAC `l:idx` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(l:idx) IN rh_bose_l (TT:(R)rh_bose)` ASSUME_TAC THENL
     [ASM_SMT_TAC[rh_bose_embeds]; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_SIGNAL_RENAME_APPLY; RH_TRANSFER_CELL_MV_RENAME_ONE;
                 RING_0]]);;

let RH_TRANSFER_LOCALIZED_TAPS = prove
 (`!(r:R ring) (TT:(R)rh_bose) H C s x.
        rh_transfer_localized r TT H C s x ==> rh_bose_taps r TT x (vec 0)`,
  ASM_SMT_TAC[rh_transfer_localized; rh_bose_tapped; RH_PAIR_PL_ZERO; RH_PL_CONST_ZERO]);;

let RH_TRANSFER_LOCALIZED_FITS = prove
 (`!(r:R ring) (TT:(R)rh_bose) H C s x m g i P.
        rh_transfer_localized r TT H C s x /\ rh_transfer_gap_g g <= H /\
        P IN rh_transfer_gap_spec r TT m g i x
        ==> rh_transfer_fits C s P`,
  REWRITE_TAC[rh_transfer_localized] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  TRANS_TAC LIB_EREAL_LE_TRANS `lib_ereal (rh_transfer_gap_g g)` THEN
  ASM_REWRITE_TAC[LIB_EREAL_LE] THEN
  UNDISCH_TAC `P IN rh_transfer_gap_spec (r:R ring) TT m g i x` THEN
  ASM_SIMP_TAC[rh_transfer_gap_spec; IN_ELIM_THM; RH_BOSE_TAG_RULES; RH_BOSE_TAPPED_READ]);;

let RH_TRANSFER_LOCALIZED_HIGH_TAP = prove
 (`!(r:R ring) (TT:(R)rh_bose) H C s x (g:num#real).
        (!c. c IN C ==> rh_transfer_cut c) /\ s SUBSET C /\
        rh_transfer_localized r TT H C s x /\ ~(s = {}) /\
        rh_transfer_gap_g g <= H
        ==> ?u. rh_bose_taps r TT x u /\ rh_transfer_gap_g g < rh_pair_b u`,
  ASM_SMT_TAC[rh_transfer_localized; RH_PL_CVX_EXISTS_PAIR_LE; rh_bose_tapped; RH_PL_EVAL_ORIGIN;
    LIB_EREAL_LE; RH_PAIR_APPLY_ZERO; RH_TRANSFER_FITS_UNIQUE; RH_TRANSFER_FITS_ZERO;
    EMPTY_SUBSET]);;

let RH_TRANSFER_LOCALIZED_LOCATE = prove
 (`!(r:R ring) (TT:(R)rh_bose) H C s t x y m g i P.
        rh_bose r TT /\
        rh_transfer_localized r TT H C s x /\
        rh_transfer_localized r TT H C t y /\ rh_transfer_gap_g g <= H /\
        P IN rh_transfer_gap_spec r TT m g i
               (ring_mul (rh_bose_signals r TT) x y)
        ==> ?X Y. rh_momentum_sums_to X Y P /\
                  rh_transfer_fits C s X /\ rh_transfer_fits C t Y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_transfer_localized] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `f:pl` STRIP_ASSUME_TAC) ASSUME_TAC))
     MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `w:pl` STRIP_ASSUME_TAC) ASSUME_TAC))
     STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `lib_ereal_le (rh_pl_eval (rh_pl_conv f w) P) (lib_ereal H)`
  ASSUME_TAC THENL
   [TRANS_TAC LIB_EREAL_LE_TRANS `lib_ereal (rh_transfer_gap_g g)` THEN
    ASM_REWRITE_TAC[LIB_EREAL_LE] THEN
    UNDISCH_TAC `P IN rh_transfer_gap_spec (r:R ring) TT m g i
                   (ring_mul (rh_bose_signals r TT) x y)` THEN
    REWRITE_TAC[rh_transfer_gap_spec; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RH_BOSE_TAG_RULES; RH_BOSE_TAPPED_READ; RH_BOSE_TAPPED_MUL;
      RH_PL_FINITE_CONV_OF_NONNEG; RH_PL_CONST_ZERO];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_TRANSFER_CONV_BOUND; LIB_EREAL_LE_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Resolutions.                                                              *)
(* ------------------------------------------------------------------------- *)

let rh_transfer_resolution = new_definition
 `rh_transfer_resolution (r:R ring) (TT:(R)rh_bose) (H:real)
                         (C:(real^2#real)->bool) (x:idx->(idx->num)->R)
                         (u:((real^2#real)->bool)->idx->(idx->num)->R) <=>
    (!s. s SUBSET C ==> u s IN ring_carrier (rh_bose_signals r TT)) /\
    ring_sum (rh_bose_signals r TT) {s | s SUBSET C} u = x /\
    (!s. s SUBSET C ==> rh_transfer_localized r TT H C s (u s))`;;

let RH_TRANSFER_CELL_SPEC_SUM_GAP = prove
 (`!(r:R ring) (k:K ring) pr (TT:(R)rh_bose) m g i
    (S:B->bool) (f:B->idx->(idx->num)->R) P.
        field k /\ ring_homomorphism (r,k) pr /\ rh_bose r TT /\
        rh_transfer_gap r k pr g /\
        FINITE S /\ (!j. j IN S ==> f j IN ring_carrier (rh_bose_signals r TT)) /\
        P IN rh_transfer_gap_spec r TT m g i (ring_sum (rh_bose_signals r TT) S f)
        ==> ?j. j IN S /\ P IN rh_transfer_gap_spec r TT m g i (f j)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:R ring`; `k:K ring`; `pr:R->K`; `rh_bose_l (TT:(R)rh_bose)`;
                 `m:num`; `rh_bose_signals (r:R ring) (TT:(R)rh_bose)`;
                 `rh_signal_c (r:R ring) (rh_bose_l (TT:(R)rh_bose)):(idx->R)->idx->(idx->num)->R`;
                 `rh_transfer_gap_spec (r:R ring) TT m g`]
               RH_TRANSFER_SPECTRA_SPEC_SUM) THEN
  ASM_SIMP_TAC[RH_TRANSFER_GAP_SPECTRA]);;

let RH_TRANSFER_RESOLUTION_EMBEDS = prove
 (`!(r:R ring) (TT:(R)rh_bose) UU e H C x u.
        FINITE C /\ rh_bose r TT /\ rh_bose r UU /\
        rh_bose_embeds r TT UU e /\
        rh_transfer_resolution r TT H C x u
        ==> rh_transfer_resolution r UU H C
              (rh_signal_rename r (rh_bose_l TT) e x)
              (\s. rh_signal_rename r (rh_bose_l TT) e (u s))`,
  ASM_SMT_TAC[rh_transfer_resolution; RH_TRANSFER_CELL_RENAME_IN; RING_HOMOMORPHISM_SUM;
    RH_TRANSFER_CELL_RENAME_HOM; FINITE_POWERSET; o_DEF; RH_TRANSFER_LOCALIZED_EMBEDS]);;

let RH_TRANSFER_RESOLUTION_SPLIT = prove
 (`!(r:R ring) (k:K ring) pr (TT:(R)rh_bose) m g H C x u pool c.
        field k /\ ring_homomorphism (r,k) pr /\ rh_bose r TT /\
        rh_transfer_gap r k pr g /\ FINITE C /\
        rh_transfer_resolution r TT H C x u /\
        (!S. S SUBSET {s | s SUBSET C}
             ==> ring_sum (rh_bose_signals r TT) S u IN pool) /\
        rh_transfer_gap_g g <= H /\ c IN C
        ==> ?y z. y IN pool /\ z IN pool /\
                  ring_add (rh_bose_signals r TT) y z = x /\
                  rh_transfer_gap_spec r TT m g m y SUBSET
                  {X | lib_ereal_lt (rh_momentum_coord X (FST c))
                                    (lib_ereal (SND c))} /\
                  rh_transfer_gap_spec r TT m g m z SUBSET
                  {X | lib_ereal_lt (lib_ereal (SND c))
                                    (rh_momentum_coord X (FST c))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `rh_transfer_resolution (r:R ring) TT H C x u`) THEN
  REWRITE_TAC[rh_transfer_resolution] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!S. (!s. s IN S ==> s SUBSET C)
        ==> FINITE S /\
            !X. X IN rh_transfer_gap_spec (r:R ring) TT m g m
                       (ring_sum (rh_bose_signals r TT) S u)
                ==> ?s:(real^2#real)->bool. s IN S /\ rh_transfer_fits C s X`
  (LABEL_TAC "cl") THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_POWERSET; RH_TRANSFER_CELL_SPEC_SUM_GAP;
      RH_TRANSFER_LOCALIZED_FITS];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sum (rh_bose_signals r TT)
       {s:(real^2#real)->bool | s SUBSET C /\ ~(c IN s)}
       (u:((real^2#real)->bool)->idx->(idx->num)->R)`;
    `ring_sum (rh_bose_signals r TT)
       {s:(real^2#real)->bool | s SUBSET C /\ c IN s}
       (u:((real^2#real)->bool)->idx->(idx->num)->R)`] THEN
  MAP_EVERY (fun t -> USE_THEN "cl" (MP_TAC o SPEC t))
   [`{s:(real^2#real)->bool | s SUBSET C /\ c IN s}`;
    `{s:(real^2#real)->bool | s SUBSET C /\ ~(c IN s)}`] THEN
  SIMP_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN SET_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN SET_TAC[];
    EXPAND_TAC "x" THEN
    SUBGOAL_THEN
     `{s:(real^2#real)->bool | s SUBSET C} =
      {s | s SUBSET C /\ ~(c IN s)} UNION {s | s SUBSET C /\ c IN s}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_UNION THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_transfer_fits]);;

let RH_TRANSFER_RESOLUTION_SPECTRUM = prove
 (`!(r:R ring) (k:K ring) pr (TT:(R)rh_bose) m g H C x u i s.
        field k /\ ring_homomorphism (r,k) pr /\ rh_bose r TT /\
        rh_transfer_gap r k pr g /\ FINITE C /\
        rh_transfer_resolution r TT H C x u /\
        rh_transfer_gap_g g <= H /\ s SUBSET C
        ==> rh_transfer_gap_spec r TT m g i (u s) SUBSET
            rh_transfer_gap_spec r TT m g i x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `rh_transfer_resolution (r:R ring) TT H C x u`) THEN
  REWRITE_TAC[rh_transfer_resolution] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `x = ring_add (rh_bose_signals r TT)
          ((u:((real^2#real)->bool)->idx->(idx->num)->R) s)
          (ring_sum (rh_bose_signals (r:R ring) TT)
             ({t:(real^2#real)->bool | t SUBSET C} DELETE s) u)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DELETE; IN_ELIM_THM; FINITE_POWERSET] THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:A ring) x y. x IN ring_carrier r /\ y IN ring_carrier r
                       ==> x = ring_add r y (ring_sub r x y)`) THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "x" THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:idx`,`:L`]
    RH_TRANSFER_SPECTRA_SUBSET_SUM_OF_DISJOINT) THEN
  MAP_EVERY EXISTS_TAC
   [`r:R ring`; `k:K ring`; `pr:R->K`; `rh_bose_l (TT:(R)rh_bose)`; `m:num`;
    `rh_signal_c (r:R ring) (rh_bose_l (TT:(R)rh_bose))
     :(idx->R)->idx->(idx->num)->R`] THEN
  ASM_SIMP_TAC[RH_TRANSFER_GAP_SPECTRA; RING_SUM; DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[RH_TRANSFER_CELL_SPEC_SUM_GAP; FINITE_DELETE; RH_TRANSFER_FITS_UNIQUE;
    RH_TRANSFER_LOCALIZED_FITS; FINITE_POWERSET]);;

let RH_TRANSFER_RESOLUTION_PRODUCT = prove
 (`!(r:R ring) (k:K ring) pr (TT:(R)rh_bose) m g H C x u y v i P.
        field k /\ ring_homomorphism (r,k) pr /\ rh_bose r TT /\
        rh_transfer_gap r k pr g /\ FINITE C /\
        (!c. c IN C ==> rh_transfer_cut c) /\
        rh_transfer_resolution r TT H C x u /\
        rh_transfer_resolution r TT H C y v /\
        rh_transfer_gap_g g <= H /\
        P IN rh_transfer_gap_spec r TT m g i
               (ring_mul (rh_bose_signals r TT) x y)
        ==> ?X Y X' Y' a b.
              rh_transfer_close C X X' /\ rh_transfer_close C Y Y' /\
              rh_momentum_sums_to X' Y' P /\
              X IN rh_transfer_gap_spec r TT m g (a + 1) x /\
              Y IN rh_transfer_gap_spec r TT m g (b + 1) y /\
              a < i /\ b < i /\
              (a + b < i \/
               rh_transfer_close C X rh_momentum_zero /\
               rh_transfer_close C Y rh_momentum_zero)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `rh_transfer_resolution (r:R ring) TT H C x u`) THEN
  MP_TAC(ASSUME `rh_transfer_resolution (r:R ring) TT H C y v`) THEN
  REWRITE_TAC[rh_transfer_resolution] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {s:(real^2#real)->bool | s SUBSET C}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_POWERSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:idx->(idx->num)->R) IN ring_carrier (rh_bose_signals r TT)`
  ASSUME_TAC THENL [EXPAND_TAC "y" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `k:K ring`; `pr:R->K`; `TT:(R)rh_bose`; `m:num`;
                 `g:num#real`; `i:num`; `{s:(real^2#real)->bool | s SUBSET C}`]
         RH_TRANSFER_CELL_SPEC_SUM_GAP) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL
     [`\s:(real^2#real)->bool.
          ring_mul (rh_bose_signals (r:R ring) TT) (u s) y`; `P:momentum`] th) THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUM_RMUL; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:(real^2#real)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL
     [`\t:(real^2#real)->bool.
          ring_mul (rh_bose_signals (r:R ring) TT)
                   (u (s:(real^2#real)->bool)) (v t)`; `P:momentum`] th)) THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUM_LMUL; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(real^2#real)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(u:((real^2#real)->bool)->idx->(idx->num)->R) s IN
    ring_carrier (rh_bose_signals r TT) /\
    v (t:(real^2#real)->bool) IN ring_carrier (rh_bose_signals r TT) /\
    rh_transfer_localized r TT H C s (u s) /\
    rh_transfer_localized r TT H C t (v t)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `P IN rh_transfer_gap_spec (r:R ring) TT m g i
          (ring_mul (rh_bose_signals r TT) (v (t:(real^2#real)->bool))
                    (u (s:(real^2#real)->bool)))`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RING_MUL_SYM o rand o rand o snd) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bose_taps (r:R ring) TT (u (s:(real^2#real)->bool)) (vec 0) /\
    rh_bose_taps r TT (v (t:(real^2#real)->bool)) (vec 0) /\
    (~(s = {}) ==> !l. l IN rh_bose_l TT ==> u s l monomial_1 = ring_0 r) /\
    (~(t = {}) ==> !l. l IN rh_bose_l TT ==> v t l monomial_1 = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TRANSFER_LOCALIZED_TAPS; rh_transfer_localized];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?X' Y'. rh_momentum_sums_to X' Y' P /\
            rh_transfer_fits C s X' /\ rh_transfer_fits C t Y'`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_TRANSFER_LOCALIZED_LOCATE]; ALL_TAC] THEN
  MAP_EVERY (fun (x,y) -> MP_TAC(ISPECL
   [`r:R ring`; `TT:(R)rh_bose`; `m:num`; `g:num#real`; `i:num`; x; y;
    `P:momentum`] RH_TRANSFER_GAP_FIRST_TAG))
   [`(v:((real^2#real)->bool)->idx->(idx->num)->R) t`,
    `(u:((real^2#real)->bool)->idx->(idx->num)->R) s`;
    `(u:((real^2#real)->bool)->idx->(idx->num)->R) s`,
    `(v:((real^2#real)->bool)->idx->(idx->num)->R) t`] THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `X:momentum`)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `Y:momentum`)))) THEN
  SUBGOAL_THEN
   `rh_transfer_fits C s X /\ rh_transfer_fits C t Y /\
    X IN rh_transfer_gap_spec (r:R ring) TT m g (a + 1) x /\
    Y IN rh_transfer_gap_spec r TT m g (b + 1) y`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_TRANSFER_LOCALIZED_FITS] THEN CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `(x:momentum) IN s ==> s SUBSET t ==> x IN t`)) THEN
    ASM_SMT_TAC[RH_TRANSFER_RESOLUTION_SPECTRUM];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`X:momentum`; `Y:momentum`; `X':momentum`; `Y':momentum`; `a:num`; `b:num`] THEN
  ASM_SMT_TAC[RH_TRANSFER_FITS_CLOSE; RH_TRANSFER_FITS_ZERO; RH_TRANSFER_GAP_COUNT;
    RH_TRANSFER_LOCALIZED_HIGH_TAP]);;
