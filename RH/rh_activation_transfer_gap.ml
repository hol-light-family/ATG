(* ========================================================================= *)
(* Spectra at a fixed gap. Pointwise success on a compact set gives success  *)
(* by a single certificate (RH_TRANSFER_COMPACT_TAG); a momentum with        *)
(* bounded coordinates is zero. For gap data (a prime p whose multiples      *)
(* contain the kernel of the reduction, a gap G > 0) the spectrum of a       *)
(* signal at tag i is the set of momenta where no certificate at tag         *)
(* min i m clears G; these spectra on all signals of a system satisfy        *)
(* rh_transfer_spectra (RH_TRANSFER_GAP_SPECTRA), with the ideal property    *)
(* on taps at the origin and the counting of the first tags of a failing     *)
(* product (RH_TRANSFER_GAP_FIRST_TAG, RH_TRANSFER_GAP_COUNT).               *)
(*                                                                           *)
(*   RH_TRANSFER_COMPACT_TAG, RH_TRANSFER_EQ_ZERO_OF_BOUNDED_COORD           *)
(*   rh_transfer_gap r k pr g       g is valid gap data                      *)
(*   rh_transfer_gap_p g, rh_transfer_gap_g g   the prime p and the gap G    *)
(*   rh_transfer_gap_spec r TT m g i x          the spectrum of x at tag i   *)
(*   RH_TRANSFER_GAP_SPECTRA                    rh_transfer_spectra for it   *)
(*   RH_TRANSFER_GAP_SPEC_MONO_TAG, _BOUND, _EMPTY_OF_CONST, _KERNEL_SIGNAL, *)
(*   _CONST_OF_EMPTY, _EMPTY_MUL, _FIRST_TAG, _COUNT                         *)
(*                                                                           *)
(* Encoding (RH/rh_activation_transfer_raw.ml,                               *)
(* RH/rh_activation_transfer_profile.ml, RH/rh_pressure_tag_basic.ml).       *)
(*  - Rings as in RH/rh_activation_transfer_raw.ml: r:R ring, the field      *)
(*    k:K ring and the reduction pr:R->K. Bose systems are TT:(R)rh_bose;    *)
(*    the signals form the ring rh_bose_signals r TT (elements               *)
(*    idx->(idx->num)->R), with the label signals embedded by                *)
(*    rh_signal_c r (rh_bose_l TT); certificates and taps are                *)
(*    rh_bose_tag r TT p n x f and rh_bose_taps r TT x u, the origin is      *)
(*    vec 0, a constant certificate is rh_pl_const c, and the value of f at  *)
(*    P is rh_pl_eval f P, an extended real (lib_ereal, lib_ereal_le,        *)
(*    lib_ereal_lt); the coordinates of a momentum are                       *)
(*    rh_momentum_coord P u and the zero momentum is rh_momentum_zero.       *)
(*    Compactness and continuity are stated as in                            *)
(*    RH/rh_activation_transfer_statement.ml.                                *)
(*  - Gap data are a pair g:num#real (p = FST g, G = SND g) with the         *)
(*    validity rh_transfer_gap r k pr g (the kernel condition and &0 < G);   *)
(*    rh_transfer_gap_spec takes the system and m. The spectra are the data  *)
(*    (rh_bose_signals r TT, rh_signal_c r (rh_bose_l TT),                   *)
(*    rh_transfer_gap_spec r TT m g), and RH_TRANSFER_GAP_SPECTRA states     *)
(*    rh_transfer_spectra (RH/rh_activation_transfer_raw.ml) for them.       *)
(*  - The typing is explicit: signals x y in the signal ring, the label      *)
(*    signal f of RH_TRANSFER_GAP_KERNEL_SIGNAL with values in the carrier   *)
(*    of r, rh_bose r TT, field k and pr a ring homomorphism; the constant   *)
(*    coefficient of x l is x l monomial_1.                                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_tag_basic.ml";;
needs "RH/rh_activation_transfer_raw.ml";;
needs "RH/rh_activation_transfer_profile.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Compactness of certificates, bounded momenta.                             *)
(* ------------------------------------------------------------------------- *)

let RH_TRANSFER_GAP_CONTINUOUS_UNIT = prove
 (`continuous_map (lib_ereal_topology,euclideanreal) lib_ereal_unit`,
  ASM_SMT_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP; LIB_EREAL_UNIT_HOMEOMORPHIC_MAP;
    CONTINUOUS_MAP_IN_SUBTOPOLOGY]);;

let RH_TRANSFER_GAP_OPEN_LT = prove
 (`!(top:A topology) (g:A->real) (h:A->lib_ereal).
        continuous_map (top,euclideanreal) g /\
        continuous_map (top,lib_ereal_topology) h
        ==> open_in top {x | x IN topspace top /\
                             lib_ereal_lt (lib_ereal (g x)) (h x)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIB_EREAL_UNIT_LT] THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_REAL_LT THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\x. lib_ereal_unit (lib_ereal ((g:A->real) x))) =
                  lib_ereal_unit o lib_ereal o g`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; RH_TRANSFER_GAP_CONTINUOUS_UNIT;
      RH_MOMENTUM_CONTINUOUS_LIB_EREAL];
    SUBGOAL_THEN `(\x. lib_ereal_unit ((h:A->lib_ereal) x)) =
                  lib_ereal_unit o h`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_COMPOSE; RH_TRANSFER_GAP_CONTINUOUS_UNIT]]);;

let RH_TRANSFER_GAP_TAG_FINITE_SUP = prove
 (`!(r:R ring) (TT:(R)rh_bose) p i x (F0:pl->bool).
        FINITE F0 /\ (!f. f IN F0 ==> rh_bose_tag r TT p i x f) /\
        (?f0. rh_bose_tag r TT p i x f0)
        ==> ?f. rh_bose_tag r TT p i x f /\ !f'. f' IN F0 ==> rh_pl_le f' f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`F0:pl->bool`,`F0:pl->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`f1:pl`; `F1:pl->bool`] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:pl` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `rh_pl_sup f f1` THEN ASM_SMT_TAC[RH_BOSE_TAG_RULES; rh_pl_le; RH_PL_SUP_APPLY]);;

let RH_TRANSFER_GAP_EREAL_LTE_TRANS = prove
 (`!s t u. lib_ereal_lt s t /\ lib_ereal_le t u ==> lib_ereal_lt s u`,
  REWRITE_TAC[LIB_EREAL_UNIT_LT; LIB_EREAL_UNIT] THEN
  REAL_ARITH_TAC);;

let RH_TRANSFER_GAP_EREAL_LET_TRANS = prove
 (`!s t u. lib_ereal_le s t /\ lib_ereal_lt t u ==> lib_ereal_lt s u`,
  REWRITE_TAC[LIB_EREAL_UNIT_LT; LIB_EREAL_UNIT] THEN
  REAL_ARITH_TAC);;

let RH_TRANSFER_COMPACT_TAG = prove
 (`!(r:R ring) (TT:(R)rh_bose) p i x (D:momentum->bool) (g:momentum->real).
        compact_in rh_momentum_topology D /\
        continuous_map (subtopology rh_momentum_topology D,euclideanreal) g /\
        (?f. rh_bose_tag r TT p i x f) /\
        (!P. P IN D
             ==> ?f. rh_bose_tag r TT p i x f /\
                     lib_ereal_lt (lib_ereal (g P)) (rh_pl_eval f P))
        ==> ?f. rh_bose_tag r TT p i x f /\
                !P. P IN D ==> lib_ereal_lt (lib_ereal (g P)) (rh_pl_eval f P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `D SUBSET topspace rh_momentum_topology /\
                compact_space (subtopology rh_momentum_topology D)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM COMPACT_IN_SUBSPACE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [compact_space]) THEN
  SUBGOAL_THEN `topspace (subtopology rh_momentum_topology D) = D`
  SUBST1_TAC THENL [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[compact_in] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (\f. {P | P IN D /\
                    lib_ereal_lt (lib_ereal ((g:momentum->real) P))
                                 (rh_pl_eval f P)})
          {f | rh_bose_tag (r:R ring) TT p i x f}`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `f2:pl` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`subtopology rh_momentum_topology D`; `g:momentum->real`;
                     `rh_pl_eval f2`] RH_TRANSFER_GAP_OPEN_LT) THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY; RH_PL_CONTINUOUS_EVAL] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN ASM SET_TAC[];
      REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(momentum->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\f. {P | P IN D /\
              lib_ereal_lt (lib_ereal (g P))
                           (rh_pl_eval f P)}`;
    `{f | rh_bose_tag (r:R ring) TT p i x f}`;
    `V:(momentum->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `F0:pl->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RH_TRANSFER_GAP_TAG_FINITE_SUP) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f3:pl` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?f'. f' IN F0 /\
                     lib_ereal_lt (lib_ereal (g P))
                                  (rh_pl_eval f' P)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `D SUBSET UNIONS (V:(momentum->bool)->bool)` THEN
    ASM_REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_TRANSFER_GAP_EREAL_LTE_TRANS; RH_PL_EVAL_MONO]);;

let RH_TRANSFER_EQ_ZERO_OF_BOUNDED_COORD = prove
 (`!(P:momentum) (G:real).
        &0 < G /\ (!u. lib_ereal_le (rh_momentum_coord P u) (lib_ereal G))
        ==> P = rh_momentum_zero`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u:real^2. lib_ereal_le (rh_momentum_coord P u) (lib_ereal(&0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:real^2` THEN
    ASM_CASES_TAC `lib_ereal_lt (lib_ereal(&0)) (rh_momentum_coord P u)` THENL
     [ALL_TAC; ASM_MESON_TAC[LIB_EREAL_NOT_LE]] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC o
      MATCH_MP LIB_EREAL_DENSE) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LIB_EREAL_LT]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `((G + &1) / a) % (u:real^2)`) THEN
    REWRITE_TAC[RH_MOMENTUM_COORD_SMUL] THEN
    MATCH_MP_TAC(TAUT `~a ==> a ==> b`) THEN REWRITE_TAC[LIB_EREAL_NOT_LE] THEN
    TRANS_TAC RH_TRANSFER_GAP_EREAL_LTE_TRANS `lib_ereal_cmul ((G + &1) / a) (lib_ereal a)` THEN
    ASM_SMT_TAC[lib_ereal_cmul; LIB_EREAL_LT; REAL_DIV_RMUL; LIB_EREAL_LE_CMUL;
      LIB_EREAL_LT_IMP_LE; REAL_LE_DIV];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_MOMENTUM_EXT; RH_MOMENTUM_ZERO_COORD; LIB_EREAL_LE_ANTISYM; RH_MOMENTUM_COORD_NEG;
    LIB_EREAL_LE_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Gap data and spectra.                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_transfer_gap_p = new_definition
 `rh_transfer_gap_p (g:num#real) = FST g`;;

let rh_transfer_gap_g = new_definition
 `rh_transfer_gap_g (g:num#real) = SND g`;;

let rh_transfer_gap = new_definition
 `rh_transfer_gap (r:R ring) (k:K ring) (pr:R->K) (g:num#real) <=>
    (!x. x IN ring_carrier r /\ pr x = ring_0 k
         ==> ring_divides r (ring_of_num r (rh_transfer_gap_p g)) x) /\
    &0 < rh_transfer_gap_g g`;;

let rh_transfer_gap_spec = new_definition
 `rh_transfer_gap_spec (r:R ring) (TT:(R)rh_bose) (m:num) (g:num#real)
                       (i:num) (x:idx->(idx->num)->R) =
    {P | !f. rh_bose_tag r TT (rh_transfer_gap_p g) (MIN i m) x f
             ==> lib_ereal_le (rh_pl_eval f P) (lib_ereal (rh_transfer_gap_g g))}`;;

let RH_TRANSFER_GAP_SPEC_MONO_TAG = prove
 (`!(r:R ring) (TT:(R)rh_bose) m g i j x.
        MIN i m <= MIN j m
        ==> rh_transfer_gap_spec r TT m g i x SUBSET
            rh_transfer_gap_spec r TT m g j x`,
  ASM_SIMP_TAC[rh_transfer_gap_spec; SUBSET; IN_ELIM_THM; RH_BOSE_TAG_LOWER]);;

let RH_TRANSFER_GAP_BOUND = prove
 (`!(r:R ring) (TT:(R)rh_bose) m g i x f P.
        P IN rh_transfer_gap_spec r TT m g i x /\
        rh_bose_tag r TT (rh_transfer_gap_p g) i x f
        ==> lib_ereal_le (rh_pl_eval f P) (lib_ereal (rh_transfer_gap_g g))`,
  REWRITE_TAC[rh_transfer_gap_spec; IN_ELIM_THM] THEN ASM_SMT_TAC[RH_BOSE_TAG_LOWER]);;

let RH_TRANSFER_GAP_EMPTY_OF_CONST = prove
 (`!(r:R ring) (TT:(R)rh_bose) m g i x c.
        rh_transfer_gap_g g < c /\
        rh_bose_tag r TT (rh_transfer_gap_p g) (MIN i m) x (rh_pl_const c)
        ==> rh_transfer_gap_spec r TT m g i x = {}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; rh_transfer_gap_spec; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RH_PL_EVAL_CONST; LIB_EREAL_LE]);;

let RH_TRANSFER_GAP_SIGNAL_C_IN = prove
 (`!(r:A ring) (Ls:idx->bool) (Xs:idx->bool) (f:idx->A).
        (!l. l IN Ls ==> f l IN ring_carrier r)
        ==> (rh_signal_c r Ls f:idx->(idx->num)->A) IN
            ring_carrier (rh_signal_ring r Ls Xs)`,
  MATCH_ACCEPT_TAC RH_BOSE_SIGNAL_C_IN);;

let RH_TRANSFER_GAP_RING_OF_NUM_PRODUCT = prove
 (`!(k:K->bool) (r:K->A ring) n.
        ring_of_num (product_ring k r) n =
        RESTRICTION k (\i. ring_of_num (r i) n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_of_num; PRODUCT_RING; RESTRICTION_EXTENSION; RESTRICTION]);;

let RH_TRANSFER_GAP_KERNEL_SIGNAL = prove
 (`!(r:R ring) (k:K ring) pr (TT:(R)rh_bose) g (f:idx->R).
        rh_transfer_gap r k pr g /\
        (!l. l IN rh_bose_l TT ==> f l IN ring_carrier r /\ pr (f l) = ring_0 k)
        ==> ring_divides (rh_bose_signals r TT)
              (ring_of_num (rh_bose_signals r TT) (rh_transfer_gap_p g))
              (rh_signal_c r (rh_bose_l TT) f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_transfer_gap] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. l IN rh_bose_l (TT:(R)rh_bose)
        ==> ?w. w IN ring_carrier r /\
                (f:idx->R) l = ring_mul r (ring_of_num r (rh_transfer_gap_p g)) w`
  MP_TAC THENL
   [ASM_SMT_TAC[ring_divides];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_TAC `w:idx->R`) THEN
  ASM_SIMP_TAC[ring_divides; RING_OF_NUM; rh_bose_signals; RH_TRANSFER_GAP_SIGNAL_C_IN] THEN
  EXISTS_TAC `(rh_signal_c (r:R ring) (rh_bose_l (TT:(R)rh_bose)) (w:idx->R)
              :idx->(idx->num)->R)` THEN
  ASM_SIMP_TAC[RH_TRANSFER_GAP_SIGNAL_C_IN] THEN
  REWRITE_TAC[rh_signal_ring; RH_TRANSFER_GAP_RING_OF_NUM_PRODUCT;
              PRODUCT_RING; rh_signal_c; RESTRICTION_EXTENSION] THEN
  ASM_SMT_TAC[RESTRICTION; RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_RING_OF_NUM;
    ring_homomorphism; RING_OF_NUM]);;

let RH_TRANSFER_GAP_SPECTRA = prove
 (`!(r:R ring) (k:K ring) pr (TT:(R)rh_bose) m g.
        field k /\ ring_homomorphism (r,k) pr /\ rh_bose r TT /\
        rh_transfer_gap r k pr g
        ==> rh_transfer_spectra r k pr (rh_bose_l TT) m (rh_bose_signals r TT)
              (rh_signal_c r (rh_bose_l TT)) (rh_transfer_gap_spec r TT m g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_transfer_gap]) THEN
  ASM_REWRITE_TAC[rh_transfer_spectra; rh_bose_signals; RH_SIGNAL_C] THEN
  REWRITE_TAC[GSYM rh_bose_signals] THEN REPEAT CONJ_TAC THENL
   [(* empty at tag 0 *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_TRANSFER_GAP_EMPTY_OF_CONST THEN
    EXISTS_TAC `rh_transfer_gap_g g + &1` THEN
    REWRITE_TAC[REAL_ARITH `x < x + &1`; ARITH_RULE `MIN 0 m = 0`] THEN
    MATCH_MP_TAC(CONJUNCT1(SPEC_ALL RH_BOSE_TAG_RULES)) THEN ASM_REWRITE_TAC[];
    (* monotone in the tag *)
    ASM_SMT_TAC[RH_TRANSFER_GAP_SPEC_MONO_TAG];
    (* inside the spectrum at tag m *)
    ASM_SMT_TAC[RH_TRANSFER_GAP_SPEC_MONO_TAG];
    (* the spectrum of 1 at tag m *)
    REWRITE_TAC[SUBSET; IN_SING] THEN X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_TRANSFER_EQ_ZERO_OF_BOUNDED_COORD THEN
    EXISTS_TAC `rh_transfer_gap_g g` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:real^2` THEN
    MP_TAC(ISPECL [`r:R ring`; `TT:(R)rh_bose`; `m:num`; `g:num#real`; `m:num`;
                   `ring_1 (rh_bose_signals (r:R ring) TT)`;
                   `rh_pair_pl (rh_pair_mk u (&0))`; `P:momentum`]
           RH_TRANSFER_GAP_BOUND) THEN
    ASM_REWRITE_TAC[RH_PL_EVAL_PAIR; RH_PAIR_MK_PROJ; LIB_EREAL_ADD_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC_ALL RH_BOSE_TAG_RULES))) THEN
    MATCH_MP_TAC(CONJUNCT1(SPEC_ALL RH_BOSE_READ_RULES)) THEN
    SUBGOAL_THEN
     `ring_1 (rh_bose_signals (r:R ring) TT) =
      rh_signal_c r (rh_bose_l TT) (\l. ring_1 r)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[rh_bose_signals; RH_SIGNAL_RING; rh_signal_c; RESTRICTION_EXTENSION;
       RING_HOMOMORPHISM_POLY_CONST; ring_homomorphism; POLY_RING];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_BOSE_TAPS_RULES; RING_1; rh_view_has];
    (* sums *)
    REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_UNION] THEN
    X_GEN_TAC `P:momentum` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[DE_MORGAN_THM; rh_transfer_gap_spec; IN_ELIM_THM;
                NOT_FORALL_THM; NOT_IMP; LIB_EREAL_NOT_LE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `f1:pl`) (X_CHOOSE_TAC `f2:pl`)) THEN
    EXISTS_TAC `rh_pl_inf f1 f2` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_BOSE_TAG_RULES];
      ASM_SMT_TAC[RH_PL_EVAL_INF; LIB_EREAL_MIN]];
    (* scalar multiples *)
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[SUBSET; rh_transfer_gap_spec; IN_ELIM_THM] THEN
    X_GEN_TAC `P:momentum` THEN DISCH_TAC THEN X_GEN_TAC `f:pl` THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `rh_signal_c (r:R ring) (rh_bose_l (TT:(R)rh_bose))
        (RESTRICTION (rh_bose_l TT) (\l. c)):idx->(idx->num)->R =
      rh_signal_c r (rh_bose_l TT) (\l. c)`
    SUBST1_TAC THENL
     [SIMP_TAC[rh_signal_c; RESTRICTION_EXTENSION; RESTRICTION];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RH_BOSE_TAG_RULES];
    (* the kernel of the reduction *)
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_TRANSFER_GAP_EMPTY_OF_CONST THEN
    EXISTS_TAC `rh_transfer_gap_g g + &1` THEN
    ASM_SMT_TAC[RH_BOSE_TAG_RULES; RH_TRANSFER_GAP_KERNEL_SIGNAL; PRODUCT_RING;
      IN_CARTESIAN_PRODUCT]]);;

let RH_TRANSFER_GAP_CONST_OF_EMPTY = prove
 (`!(r:R ring) (TT:(R)rh_bose) m g i x.
        x IN ring_carrier (rh_bose_signals r TT) /\
        rh_transfer_gap_spec r TT m g i x = {}
        ==> ?c. rh_transfer_gap_g g < c /\
                rh_bose_tag r TT (rh_transfer_gap_p g) (MIN i m) x
                  (rh_pl_const c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. ?f. rh_bose_tag (r:R ring) TT (rh_transfer_gap_p g) (MIN i m) x f /\
            lib_ereal_lt (lib_ereal (rh_transfer_gap_g g)) (rh_pl_eval f P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:momentum` THEN
    UNDISCH_TAC `rh_transfer_gap_spec (r:R ring) TT m g i x = {}` THEN
    ASM_SIMP_TAC[EXTENSION; NOT_IN_EMPTY; rh_transfer_gap_spec; IN_ELIM_THM; NOT_FORALL_THM;
      NOT_IMP; LIB_EREAL_NOT_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `TT:(R)rh_bose`; `rh_transfer_gap_p g`;
                 `MIN i m`; `x:idx->(idx->num)->R`;
                 `topspace rh_momentum_topology`;
                 `\P:momentum. rh_transfer_gap_g g`] RH_TRANSFER_COMPACT_TAG) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[compact_space; RH_MOMENTUM_COMPACT_SPACE; CONTINUOUS_MAP_CONST;
     TOPSPACE_EUCLIDEANREAL];
    ALL_TAC] THEN
  REWRITE_TAC[RH_MOMENTUM_TOPOLOGY_TOPSPACE; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:pl` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`rh_momentum_topology`;
                 `lib_ereal_unit o rh_pl_eval f`;
                 `topspace rh_momentum_topology`] CONTINUOUS_MAP_ATTAINS_INF) THEN
  REWRITE_TAC[GSYM compact_space; RH_MOMENTUM_COMPACT_SPACE;
              SUBTOPOLOGY_TOPSPACE; RH_MOMENTUM_TOPOLOGY_TOPSPACE; IN_UNIV;
              UNIV_NOT_EMPTY; o_THM] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; RH_TRANSFER_GAP_CONTINUOUS_UNIT; RH_PL_CONTINUOUS_EVAL];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 LIB_EREAL_UNIT)] THEN
  DISCH_THEN(X_CHOOSE_TAC `P0:momentum`) THEN
  SUBGOAL_THEN
   `lib_ereal_lt (lib_ereal (rh_transfer_gap_g g)) (rh_pl_eval f P0)`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC o
    MATCH_MP LIB_EREAL_DENSE) THEN
  EXISTS_TAC `c:real` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LIB_EREAL_LT]; ALL_TAC] THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
    (CONJUNCT2(SPEC_ALL RH_BOSE_TAG_RULES)))))))) THEN
  EXISTS_TAC `f:pl` THEN ASM_SMT_TAC[rh_pl_le; RH_PL_CONST_APPLY; RH_PL_EVAL_OF;
    RH_TRANSFER_GAP_EREAL_LTE_TRANS; LIB_EREAL_LT]);;

let RH_TRANSFER_GAP_EMPTY_MUL = prove
 (`!(r:R ring) (TT:(R)rh_bose) m g i x y.
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT) /\
        rh_transfer_gap_spec r TT m g i x = {} /\ rh_bose_taps r TT y (vec 0)
        ==> rh_transfer_gap_spec r TT m g i
              (ring_mul (rh_bose_signals r TT) x y) = {}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_TRANSFER_GAP_CONST_OF_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC RH_TRANSFER_GAP_EMPTY_OF_CONST THEN EXISTS_TAC `c:real` THEN
  ASM_SMT_TAC[RH_BOSE_TAG_RULES]);;

let RH_TRANSFER_GAP_FIRST_TAG = prove
 (`!(r:R ring) (TT:(R)rh_bose) m g i x y P.
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT) /\
        rh_bose_taps r TT y (vec 0) /\
        P IN rh_transfer_gap_spec r TT m g i
               (ring_mul (rh_bose_signals r TT) x y)
        ==> ?a. a < i /\ rh_transfer_gap_spec r TT m g a x = {} /\
                ~(rh_transfer_gap_spec r TT m g (a + 1) x = {})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?j. j <= i /\ ~(rh_transfer_gap_spec (r:R ring) TT m g j x = {})`
  MP_TAC THENL
   [EXISTS_TAC `i:num` THEN ASM_SMT_TAC[RH_TRANSFER_GAP_EMPTY_MUL];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(rh_transfer_gap_spec (r:R ring) TT m g 0 x = {})` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RH_TRANSFER_GAP_EMPTY_OF_CONST THEN
    EXISTS_TAC `rh_transfer_gap_g g + &1` THEN
    ASM_SIMP_TAC[REAL_ARITH `x < x + &1`; ARITH_RULE `MIN 0 m = 0`; RH_BOSE_TAG_RULES];
    ALL_TAC] THEN
  EXISTS_TAC `j - 1` THEN
  ASM_SMT_TAC[]);;

let RH_TRANSFER_GAP_COUNT = prove
 (`!(r:R ring) (k:K ring) pr (TT:(R)rh_bose) m g i x y P a b.
        rh_transfer_gap r k pr g /\
        x IN ring_carrier (rh_bose_signals r TT) /\
        y IN ring_carrier (rh_bose_signals r TT) /\
        rh_bose_taps r TT x (vec 0) /\ rh_bose_taps r TT y (vec 0) /\
        (!l. l IN rh_bose_l TT ==> x l monomial_1 = ring_0 r) /\
        (?u. rh_bose_taps r TT x u /\ rh_transfer_gap_g g < rh_pair_b u) /\
        P IN rh_transfer_gap_spec r TT m g i
               (ring_mul (rh_bose_signals r TT) x y) /\
        rh_transfer_gap_spec r TT m g a x = {} /\
        rh_transfer_gap_spec r TT m g b y = {}
        ==> a + b < i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_transfer_gap] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `TT:(R)rh_bose`; `m:num`; `g:num#real`; `a:num`;
                 `x:idx->(idx->num)->R`] RH_TRANSFER_GAP_CONST_OF_EMPTY) THEN
  MP_TAC(ISPECL [`r:R ring`; `TT:(R)rh_bose`; `m:num`; `g:num#real`; `b:num`;
                 `y:idx->(idx->num)->R`] RH_TRANSFER_GAP_CONST_OF_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `e = min (min c d) (rh_pair_b u)` THEN
  SUBGOAL_THEN `rh_transfer_gap_g g < e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `P IN rh_transfer_gap_spec (r:R ring) TT m g i
                     (ring_mul (rh_bose_signals r TT) x y)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `rh_transfer_gap_spec (r:R ring) TT m g i
                  (ring_mul (rh_bose_signals r TT) x y) = {}`
  (fun th -> REWRITE_TAC[th; NOT_IN_EMPTY]) THEN
  MATCH_MP_TAC RH_TRANSFER_GAP_EMPTY_OF_CONST THEN EXISTS_TAC `e:real` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RH_BOSE_TAG_LOWER THEN
  EXISTS_TAC `MIN a m + MIN b m` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  ASM_SMT_TAC[RH_BOSE_TAG_RULES; rh_pl_le; RH_PL_CONST_APPLY]);;
