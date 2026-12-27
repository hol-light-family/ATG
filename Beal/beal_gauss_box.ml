(* ========================================================================= *)
(* Compact boxes of prices: for a bounded range of temperatures a compact    *)
(* space of good lifts to the arena field, below the cold price on integral  *)
(* constant tensors, accommodates all thermal samples of a cold price above  *)
(* a finite place.                                                           *)
(*                                                                           *)
(* The constants and theorems.                                               *)
(*   :beal_gbox                    a box, the pair (top,lab); validity       *)
(*                                 beal_gauss_box ka kb H a b                *)
(*   beal_gauss_box_top b, beal_gauss_box_lab b                              *)
(*                                 the two components of a box               *)
(*   beal_gauss_box_omega b        the points of the topology                *)
(*                                 beal_gauss_box_top b                      *)
(*   BEAL_GAUSS_BOX_COMPACT, _LAB, _GOOD, _UPPER, _CONTINUOUS_AV,            *)
(*     _CONTINUOUS_PRICE           the conjuncts of the validity             *)
(*   beal_gauss_box_covers k ka H a b i v t                                  *)
(*                                 every thermal sample above v at           *)
(*                                 temperature t is lifted by a point of b   *)
(*   beal_gauss_box_valid ka H a g p                                         *)
(*                                 p is a good lift with absolute values     *)
(*                                 bounded by g, below the cold price on     *)
(*                                 integral constant tensors                 *)
(*   BEAL_GAUSS_BOX_VALID_GOOD, _BDD, _UPPER                                 *)
(*                                 its conjuncts                             *)
(*   BEAL_GAUSS_BOX_VALID_LIMIT    valid prices have valid limits along      *)
(*                                 ultrafilters                              *)
(*   :beal_gcode                   the codes of prices                       *)
(*   beal_gauss_box_code p         the code of the price p                   *)
(*   BEAL_GAUSS_EXISTS_VALID_BOX   the valid prices, up to their codes, form *)
(*                                 a box                                     *)
(*   BEAL_GAUSS_SAMPLE_DENSE       the values log (av x) of a thermal sample *)
(*                                 at the units are dense                    *)
(*   BEAL_GAUSS_DENOMINATOR        a nonzero integer multiple of x is        *)
(*                                 integral                                  *)
(*   BEAL_GAUSS_SAMPLE_BDD         the samples of a range of temperatures    *)
(*                                 are bounded at x                          *)
(*   BEAL_GAUSS_EXISTS_BOX         a box that covers the samples of a range  *)
(*                                 of temperatures                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Fields, arenas, prices, beal_gauss_good: Beal/beal_gauss_system.ml,     *)
(*   Beal/beal_gauss_lift.ml. A cold price is its value function             *)
(*   H:(real^2)layout->(idx->A)->real option with rh_cold_price ka H         *)
(*   (Tensor/rh_price_defs.ml), and its real value is                        *)
(*   rh_flex_price_real H L TT; a thermal sample is a pair av, price with    *)
(*   rh_cold_price_sample ka H k i t v av price                              *)
(*   (Tensor/rh_price_product_formula.ml), v IN tr_arith_fin_place k.        *)
(* - A box is the pair b = (top,lab) : beal_gbox over the type variable W of *)
(*   the samples: the space of the box is the topology top on W, its points  *)
(*   are beal_gauss_box_omega b = topspace top, and lab is used on them. The *)
(*   validity predicate beal_gauss_box ka kb H a b has the conjuncts:        *)
(*   compactness, lab gives price models on the field kb, they are good,     *)
(*   they are below the cold price on integral constant tensors, the         *)
(*   continuity of the absolute values (at the elements of kb) and of the    *)
(*   prices (at the tensors over kb typed on the format); continuity is      *)
(*   continuous_map (top,euclideanreal). That H is a cold price and a an     *)
(*   arena is not part of it.                                                *)
(* - beal_gauss_box_covers quantifies over the samples: over av and price    *)
(*   with rh_cold_price_sample; the equalities are at the elements of ka and *)
(*   at the tensors over ka typed on the format.                             *)
(* - beal_gauss_box_valid ka H a g p is a predicate on a price p; a price on *)
(*   the field kb is p with                                                  *)
(*   beal_cone_price_model p /\ beal_cone_pm_ring p = kb.                    *)
(* - A code is the pair of an absolute value and of the real prices:         *)
(*   :beal_gcode = (B->real)#((real^2)layout->(idx->B)->real).               *)
(*   The code of a price is NORMALIZED (codes are compared by equality): the *)
(*   absolute value is 0 outside the carrier and the price is 0 at tensors   *)
(*   that are not typed on the format, so that two prices on the same field  *)
(*   have the same code iff they agree at the typed arguments                *)
(*   (BEAL_GAUSS_BOX_CODE_EQ).                                               *)
(* - The type of the samples of the boxes of BEAL_GAUSS_EXISTS_VALID_BOX     *)
(*   (the image of beal_gauss_box_code on the valid prices, a subspace of    *)
(*   the codes) is named in the existence statements: W = beal_gcode.        *)
(* - An ultrafilter on I is u:(I)net with lib_ultrafilter u; limits are      *)
(*   --->.                                                                   *)
(* - That ka has characteristic zero, is algebraically closed and is         *)
(*   algebraic over its prime field is ring_char ka = 0,                     *)
(*   algebraically_closed_field ka and                                       *)
(*   !x. x IN ring_carrier ka ==> algebraic_over (subfield_generated ka {},  *)
(*   ka) I x (the forms of Beal/beal_local_model.ml,                         *)
(*   Beal/beal_bose_seed_basic.ml); that x is integral over the integers is  *)
(*   integral_element (integer_ring,ka) (ring_of_int ka) x; that the values  *)
(*   log (av x) at the units are dense is written out as in                  *)
(*   beal_gauss_extending.                                                   *)
(* - BEAL_GAUSS_BOX_VALID_LIMIT is stated for a family p i valid at EVERY    *)
(*   index i of the type I (as BEAL_GAUSS_PRICE_LIMIT); a user with a family *)
(*   on a set of the ultrafilter extends it by a valid price.                *)
(* - BEAL_GAUSS_COMPACT_SPACE_ULTRAFILTER is a library statement: a space in *)
(*   which every ultrafilter has a limit is compact (the converse is         *)
(*   RH_PRICE_LIMIT_COMPACT of Tensor/rh_price_limit.ml); it is needed for   *)
(*   BEAL_GAUSS_EXISTS_VALID_BOX.                                            *)
(* Inputs: Beal/beal_gauss_core.ml (through it Beal/beal_gauss_lift.ml:      *)
(* beal_gauss_good, beal_gauss_extending), Beal/beal_gauss_limit.ml          *)
(* (BEAL_GAUSS_PRICE_LIMIT); Tensor/rh_price_product_formula.ml (samples),   *)
(* Tensor/tr_arith_place_value.ml, Tensor/lib_nets.ml through the prelude;   *)
(* Library/fieldtheory.ml; FLT/finiteplacelog.ml (NOT in the prelude:        *)
(* ALGEBRAIC_OVER_PRIME_SUBFIELD_NUM_INTEGRAL_MULTIPLE, for                  *)
(* BEAL_GAUSS_DENOMINATOR and BEAL_GAUSS_SAMPLE_BDD; as in                   *)
(* Beal/beal_local_model_construction.ml).                                   *)
(* Lemmas of the proofs: the definition beal_gauss_box_code_top (the         *)
(* topology of pointwise convergence on the codes: the product of two        *)
(* product topologies; the boxes of BEAL_GAUSS_EXISTS_VALID_BOX are its      *)
(* subspaces) with BEAL_GAUSS_BOX_CODE_TOP_TOPSPACE, _CODE_TOP_LIMIT,        *)
(* _CODE_TOP_CONTINUOUS; and the lemmas BEAL_GAUSS_BOX_LIMIT_PRICE           *)
(* (BEAL_GAUSS_PRICE_LIMIT along the identity model), _BOX_PM_CLAUSES,       *)
(* _BOX_CODE_RING, _BOX_INTEGRAL_LE_ONE, _BOX_SAMPLE_AV, _BOX_BOT_LE_REAL.   *)
(* The proof of BEAL_GAUSS_SAMPLE_BDD bounds (v z)^t below by                *)
(* (min (v z) 1)^d.                                                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 36 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_gauss_core.ml";;
needs "Beal/beal_gauss_limit.ml";;
needs "FLT/finiteplacelog.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Boxes: the pair (top,lab). Type variables: A the base field, B the arena  *)
(* field, W the type of the samples (beal_gauss_box_omega b is the set of    *)
(* points of the topology top on W).                                         *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_gbox",`:(W)topology#(W->beal_pmb)`);;

let beal_gauss_box_top = new_definition
 `beal_gauss_box_top (b:beal_gbox) = FST b`;;

let beal_gauss_box_lab = new_definition
 `beal_gauss_box_lab (b:beal_gbox) = SND b`;;

let beal_gauss_box_omega = new_definition
 `beal_gauss_box_omega (b:beal_gbox) = topspace (beal_gauss_box_top b)`;;

let beal_gauss_box = new_definition
 `beal_gauss_box (ka:A ring) (kb:B ring)
                 (H:plane_price) (a:beal_arena)
                 (b:beal_gbox) <=>
    compact_space (beal_gauss_box_top b) /\
    (!s. s IN beal_gauss_box_omega b
         ==> beal_cone_price_model (beal_gauss_box_lab b s) /\
             beal_cone_pm_ring (beal_gauss_box_lab b s) = kb) /\
    (!s. s IN beal_gauss_box_omega b
         ==> beal_gauss_good ka a (beal_gauss_box_lab b s)) /\
    (!s L TT.
        s IN beal_gauss_box_omega b /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> integral_element (integer_ring,ka) (ring_of_int ka) (TT x))
        ==> rh_flex_price_real (beal_cone_pm_price (beal_gauss_box_lab b s)) L
              (\x. beal_gauss_arena_emb a (TT x)) <=
            rh_flex_price_real H L TT) /\
    (!x. x IN ring_carrier kb
         ==> continuous_map (beal_gauss_box_top b,euclideanreal)
               (\s. beal_cone_pm_av (beal_gauss_box_lab b s) x)) /\
    (!L U. (!x. x IN tr_tensor_layout_fmt L ==> U x IN ring_carrier kb)
           ==> continuous_map (beal_gauss_box_top b,euclideanreal)
                 (\s. rh_flex_price_real
                        (beal_cone_pm_price (beal_gauss_box_lab b s)) L U))`;;

(* The conjuncts of the validity, as projections.                            *)

let BEAL_GAUSS_BOX_COMPACT = prove
 (`!(ka:A ring) (kb:B ring) H a (b:beal_gbox).
        beal_gauss_box ka kb H a b ==> compact_space (beal_gauss_box_top b)`,
  SIMP_TAC[beal_gauss_box]);;

(* lab gives price models on the field kb *)
let BEAL_GAUSS_BOX_LAB = prove
 (`!(ka:A ring) (kb:B ring) H a (b:beal_gbox) s.
        beal_gauss_box ka kb H a b /\ s IN beal_gauss_box_omega b
        ==> beal_cone_price_model (beal_gauss_box_lab b s) /\
            beal_cone_pm_ring (beal_gauss_box_lab b s) = kb`,
  SIMP_TAC[beal_gauss_box]);;

let BEAL_GAUSS_BOX_GOOD = prove
 (`!(ka:A ring) (kb:B ring) H a (b:beal_gbox) s.
        beal_gauss_box ka kb H a b /\ s IN beal_gauss_box_omega b
        ==> beal_gauss_good ka a (beal_gauss_box_lab b s)`,
  SIMP_TAC[beal_gauss_box]);;

let BEAL_GAUSS_BOX_UPPER = prove
 (`!(ka:A ring) (kb:B ring) H a (b:beal_gbox) s L TT.
        beal_gauss_box ka kb H a b /\ s IN beal_gauss_box_omega b /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> integral_element (integer_ring,ka) (ring_of_int ka) (TT x))
        ==> rh_flex_price_real (beal_cone_pm_price (beal_gauss_box_lab b s)) L
              (\x. beal_gauss_arena_emb a (TT x)) <=
            rh_flex_price_real H L TT`,
  ASM_SMT_TAC[beal_gauss_box]);;

let BEAL_GAUSS_BOX_CONTINUOUS_AV = prove
 (`!(ka:A ring) (kb:B ring) H a (b:beal_gbox) x.
        beal_gauss_box ka kb H a b /\ x IN ring_carrier kb
        ==> continuous_map (beal_gauss_box_top b,euclideanreal)
              (\s. beal_cone_pm_av (beal_gauss_box_lab b s) x)`,
  SIMP_TAC[beal_gauss_box]);;

let BEAL_GAUSS_BOX_CONTINUOUS_PRICE = prove
 (`!(ka:A ring) (kb:B ring) H a (b:beal_gbox) L U.
        beal_gauss_box ka kb H a b /\
        (!x. x IN tr_tensor_layout_fmt L ==> U x IN ring_carrier kb)
        ==> continuous_map (beal_gauss_box_top b,euclideanreal)
              (\s. rh_flex_price_real
                     (beal_cone_pm_price (beal_gauss_box_lab b s)) L U)`,
  ASM_SMT_TAC[beal_gauss_box]);;

(* Every thermal sample above v at temperature t is lifted by a point of     *)
(* the box                                                                   *)
let beal_gauss_box_covers = new_definition
 `beal_gauss_box_covers (k:K ring) (ka:A ring)
                        (H:plane_price)
                        (a:beal_arena) (b:beal_gbox)
                        (i:K->A) (v:K->bool) (t:real) <=>
    !av price.
        rh_cold_price_sample ka H k i t v av price
        ==> ?s. s IN beal_gauss_box_omega b /\
                (!x. x IN ring_carrier ka
                     ==> beal_cone_pm_av (beal_gauss_box_lab b s)
                           (beal_gauss_arena_emb a x) = av x) /\
                (!L TT. (!x. x IN tr_tensor_layout_fmt L
                             ==> TT x IN ring_carrier ka)
                        ==> rh_flex_price_real
                              (beal_cone_pm_price (beal_gauss_box_lab b s)) L
                              (\x. beal_gauss_arena_emb a (TT x)) =
                            rh_flex_price_real price L TT)`;;

(* ------------------------------------------------------------------------- *)
(* Valid prices: good lifts with bounded absolute values, below the cold     *)
(* price on integral constant tensors.                                       *)
(* ------------------------------------------------------------------------- *)

let beal_gauss_box_valid = new_definition
 `beal_gauss_box_valid (ka:A ring)
                       (H:plane_price)
                       (a:beal_arena) (g:B->real) (p:beal_pmb) <=>
    beal_gauss_good ka a p /\
    (!y. y IN ring_carrier (beal_cone_pm_ring p)
         ==> beal_cone_pm_av p y <= g y) /\
    (!L TT.
        (!x. x IN tr_tensor_layout_fmt L
             ==> integral_element (integer_ring,ka) (ring_of_int ka) (TT x))
        ==> rh_flex_price_real (beal_cone_pm_price p) L
              (\x. beal_gauss_arena_emb a (TT x)) <=
            rh_flex_price_real H L TT)`;;

let BEAL_GAUSS_BOX_VALID_GOOD = prove
 (`!(ka:A ring) H a g (p:beal_pmb).
        beal_gauss_box_valid ka H a g p ==> beal_gauss_good ka a p`,
  SIMP_TAC[beal_gauss_box_valid]);;

let BEAL_GAUSS_BOX_VALID_BDD = prove
 (`!(ka:A ring) H a g (p:beal_pmb) y.
        beal_gauss_box_valid ka H a g p /\
        y IN ring_carrier (beal_cone_pm_ring p)
        ==> beal_cone_pm_av p y <= g y`,
  SIMP_TAC[beal_gauss_box_valid]);;

let BEAL_GAUSS_BOX_VALID_UPPER = prove
 (`!(ka:A ring) H a g (p:beal_pmb) L TT.
        beal_gauss_box_valid ka H a g p /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> integral_element (integer_ring,ka) (ring_of_int ka) (TT x))
        ==> rh_flex_price_real (beal_cone_pm_price p) L
              (\x. beal_gauss_arena_emb a (TT x)) <=
            rh_flex_price_real H L TT`,
  ASM_SMT_TAC[beal_gauss_box_valid]);;

let BEAL_GAUSS_BOX_LIMIT_PRICE = prove
 (`!(kb:B ring) (p:I->beal_pmb) u g.
        field kb /\ lib_ultrafilter u /\
        (!i. beal_cone_price_model (p i) /\ beal_cone_pm_ring (p i) = kb) /\
        (!i y. y IN ring_carrier kb ==> beal_cone_pm_av (p i) y <= g y)
        ==> ?v Q. rh_plane_price kb v Q /\
                  (!y. y IN ring_carrier kb
                       ==> ((\i. beal_cone_pm_av (p i) y) ---> v y) u) /\
                  (!L U. (!x. x IN tr_tensor_layout_fmt L
                              ==> U x IN ring_carrier kb)
                         ==> ((\i. rh_flex_price_real
                                     (beal_cone_pm_price (p i)) L U) --->
                              rh_flex_price_real Q L U) u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:I. rh_price (kb:B ring) tr_tensor_flat_width
            (beal_cone_pm_av (p i)) (beal_cone_pm_price (p i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_cone_price_model; rh_plane_price];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kb:B ring`; `\i:I. (kb:B ring)`; `u:(I)net`; `\(i:I) (x:B). x`;
    `\i:I. beal_cone_pm_av ((p:I->beal_pmb) i)`;
    `tr_tensor_flat_width`;
    `\i:I. beal_cone_pm_price ((p:I->beal_pmb) i)`]
   BEAL_GAUSS_PRICE_LIMIT) THEN
  ASM_SIMP_TAC[rh_price_model; EVENTUALLY_TRUE] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN EXISTS_TAC `(g:B->real) y` THEN
    ASM_SIMP_TAC[EVENTUALLY_TRUE];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:B->real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `Q:plane_price_b` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[rh_plane_price] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[tendsto_real_def] THEN
  MP_TAC(ISPECL
   [`kb:B ring`; `\i:I. (kb:B ring)`; `u:(I)net`; `\(i:I) (x:B). x`;
    `\i:I. beal_cone_pm_av ((p:I->beal_pmb) i)`; `v:B->real`;
    `\i:I. beal_cone_pm_price ((p:I->beal_pmb) i)`;
    `Q:plane_price_b`; `L:(real^2)layout`;
    `U:idx->B`] RH_PRICE_CONVERGES_REAL) THEN
  ASM_SIMP_TAC[ETA_AX; rh_price_model; EVENTUALLY_TRUE] THEN
  ASM_SMT_TAC[rh_price]);;

let BEAL_GAUSS_BOX_PM_CLAUSES = prove
 (`!(kb:B ring) v Q.
        beal_cone_pm_ring (kb,v,Q) = kb /\
        beal_cone_pm_av (kb,v,Q) = v /\
        beal_cone_pm_price (kb,v,Q) = Q`,
  REWRITE_TAC[beal_cone_pm_ring; beal_cone_pm_av; beal_cone_pm_price]);;

(* Valid prices have valid limits along ultrafilters                         *)
let BEAL_GAUSS_BOX_VALID_LIMIT = prove
 (`!(ka:A ring) (kb:B ring) H a g (p:I->beal_pmb) u.
        rh_cold_price ka H /\ beal_gauss_arena ka kb a /\
        lib_ultrafilter u /\
        (!i. beal_cone_price_model (p i) /\ beal_cone_pm_ring (p i) = kb /\
             beal_gauss_box_valid ka H a g (p i))
        ==> ?q:beal_pmb.
              beal_cone_price_model q /\ beal_cone_pm_ring q = kb /\
              beal_gauss_box_valid ka H a g q /\
              (!y. y IN ring_carrier kb
                   ==> ((\i. beal_cone_pm_av (p i) y) --->
                        beal_cone_pm_av q y) u) /\
              (!L U. (!x. x IN tr_tensor_layout_fmt L
                          ==> U x IN ring_carrier kb)
                     ==> ((\i. rh_flex_price_real (beal_cone_pm_price (p i))
                                                  L U) --->
                          rh_flex_price_real (beal_cone_pm_price q) L U) u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_gauss_arena]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [lib_ultrafilter]) THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_BOX_LIMIT_PRICE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_BOX_VALID_BDD];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->real` (X_CHOOSE_THEN
   `Q:plane_price_b` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!(i:I) r n. beal_cone_pm_av (p i) (beal_gauss_arena_var (a:beal_arena) r n) =
                exp(--r)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_BOX_VALID_GOOD; BEAL_GAUSS_GOOD_GENERIC;
                  beal_gauss_arena_generic];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r n. (v:B->real) (beal_gauss_arena_var (a:beal_arena) r n) = exp(--r)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC(ISPEC `u:(I)net` REALLIM_UNIQUE) THEN
    EXISTS_TAC
     `\i:I. beal_cone_pm_av (p i)
               (beal_gauss_arena_var (a:beal_arena) r n)` THEN
    ASM_SIMP_TAC[REALLIM_CONST];
    ALL_TAC] THEN
  EXISTS_TAC `(kb:B ring,v:B->real, Q:plane_price_b)` THEN
  ASM_REWRITE_TAC[BEAL_GAUSS_BOX_PM_CLAUSES; beal_cone_price_model] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    EXISTS_TAC `beal_gauss_arena_var (a:beal_arena) (--log x) 0` THEN
    ASM_SIMP_TAC[REAL_NEG_NEG; EXP_LOG];
    ALL_TAC] THEN
  REWRITE_TAC[beal_gauss_box_valid; BEAL_GAUSS_BOX_PM_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[beal_gauss_good; beal_gauss_arena_generic;
      BEAL_GAUSS_BOX_PM_CLAUSES] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_GAUSS_GOOD_INJ; BEAL_GAUSS_BOX_VALID_GOOD];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `u:(I)net` REALLIM_LE) THEN
    MAP_EVERY EXISTS_TAC
     [`\i:I. rh_flex_price_real (beal_cone_pm_price (p i)) L
               (\x. beal_gauss_arena_emb (a:beal_arena)
                      (beal_gauss_coeff (P:idx->(idx->num)->A) d x)) -
             beal_gauss_wt d (w:idx->real)`;
      `\i:I. rh_flex_price_real (beal_cone_pm_price (p i)) L
               (\x. beal_gauss_arena_eval (ka:A ring) (kb:B ring) nu
                      (a:beal_arena) w ((P:idx->(idx->num)->A) x)) +
             tr_tensor_flat_width (s:real^2->bool) *
             log (&(CARD (D:(idx->num)->bool)))`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REALLIM_SUB THEN ASM_SMT_TAC[REALLIM_CONST; beal_gauss_coeff;
       RING_HOMOMORPHISM_IN_CARRIER; POLY_MONOMIAL_IN_CARRIER];
      ASM_SIMP_TAC[REALLIM_ADD; REALLIM_CONST; beal_gauss_arena_eval;
        POLY_EXTEND];
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ka:A ring`; `a:beal_arena`; `(p:I->beal_pmb) i`;
                     `nu:idx->bool`; `w:idx->real`; `L:(real^2)layout`;
                     `s:real^2->bool`; `P:idx->(idx->num)->A`;
                     `D:(idx->num)->bool`; `d:idx->num`]
            BEAL_GAUSS_GOOD_LOWER) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[BEAL_GAUSS_BOX_VALID_GOOD]];
    ASM_SMT_TAC[REALLIM_UBOUND; ALWAYS_EVENTUALLY; BEAL_GAUSS_BOX_VALID_BDD];
    ASM_SMT_TAC[REALLIM_UBOUND; RING_HOMOMORPHISM_IN_CARRIER;
      INTEGRAL_ELEMENT_IN_CARRIER; ALWAYS_EVENTUALLY;
      BEAL_GAUSS_BOX_VALID_UPPER]]);;

(* ------------------------------------------------------------------------- *)
(* Codes of prices.                                                          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_gcode",
 `:(B->real)#((real^2)layout->(idx->B)->real)`);;

(* The code of a price (normalized: 0 outside the typed arguments) *)
let beal_gauss_box_code = new_definition
 `beal_gauss_box_code (p:beal_pmb) =
    ((\y. if y IN ring_carrier (beal_cone_pm_ring p)
          then beal_cone_pm_av p y else &0),
     (\L U. if !x. x IN tr_tensor_layout_fmt L
                   ==> U x IN ring_carrier (beal_cone_pm_ring p)
            then rh_flex_price_real (beal_cone_pm_price p) L U else &0))`;;

(* Equal codes: equal absolute values and prices at the typed arguments      *)
let BEAL_GAUSS_BOX_CODE_EQ = prove
 (`!(p:beal_pmb) q.
        beal_cone_pm_ring p = beal_cone_pm_ring q
        ==> (beal_gauss_box_code p = beal_gauss_box_code q <=>
             (!y. y IN ring_carrier (beal_cone_pm_ring p)
                  ==> beal_cone_pm_av p y = beal_cone_pm_av q y) /\
             (!L U. (!x. x IN tr_tensor_layout_fmt L
                         ==> U x IN ring_carrier (beal_cone_pm_ring p))
                    ==> rh_flex_price_real (beal_cone_pm_price p) L U =
                        rh_flex_price_real (beal_cone_pm_price q) L U))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_gauss_box_code; PAIR_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[]);;

(* Library: a space in which every ultrafilter has a limit is compact        *)
let BEAL_GAUSS_COMPACT_SPACE_ULTRAFILTER = prove
 (`!top:(W)topology.
        (!u:(W)net. lib_ultrafilter u /\
                    eventually (\x. x IN topspace top) u
                    ==> ?x. limit top (\x. x) x u)
        ==> compact_space top`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[COMPACT_SPACE_ALT] THEN
  X_GEN_TAC `U:(W->bool)->bool` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~ p`] THEN DISCH_TAC THEN
  ABBREV_TAC
   `fb = {topspace top DIFF UNIONS V | V |
          FINITE V /\ V SUBSET (U:(W->bool)->bool)}` THEN
  SUBGOAL_THEN `!s t:W->bool. s IN fb /\ t IN fb ==> s INTER t IN fb`
  ASSUME_TAC THENL
   [EXPAND_TAC "fb" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `V1:(W->bool)->bool` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `V2:(W->bool)->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `V1 UNION V2:(W->bool)->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; UNIONS_UNION] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!V. FINITE V /\ V SUBSET (U:(W->bool)->bool)
        ==> topspace top DIFF UNIONS V IN (fb:(W->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fb" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `lib_net_of (fb:(W->bool)->bool)` LIB_ULTRAFILTER_EXISTS) THEN
  ASM_SIMP_TAC[trivial_limit; LIB_EVENTUALLY_NET_OF; lib_tendsto; NOT_IMP] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_EMPTY];
      EXPAND_TAC "fb" THEN REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN
      X_GEN_TAC `s:W->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `V:(W->bool)->bool` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
      UNDISCH_TAC
       `~(?V. FINITE V /\ V SUBSET U /\
              topspace (top:(W)topology) SUBSET UNIONS V)` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `V:(W->bool)->bool` THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `u:(W)net` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s:W->bool. s IN fb ==> eventually (\x. x IN s) (u:(W)net)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:W->bool` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:W->bool. v IN U
                ==> eventually (\y. y IN topspace top DIFF UNIONS {v})
                               (u:(W)net)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `eventually (\x:W. x IN topspace top) (u:(W)net)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_EMPTY; EMPTY_SUBSET; UNIONS_0; DIFF_EMPTY];
    ALL_TAC] THEN
  UNDISCH_TAC
   `!u:(W)net. lib_ultrafilter u /\ eventually (\x. x IN topspace top) u
               ==> (?x. limit top (\x. x) x u)` THEN
  DISCH_THEN(MP_TAC o SPEC `u:(W)net`) THEN ASM_REWRITE_TAC[limit] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:W` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?v:W->bool. v IN U /\ x IN v` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually (\y:W. y IN v) u /\
    eventually (\y. y IN topspace top DIFF UNIONS {v}) u`
  MP_TAC THENL
   [ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM EVENTUALLY_AND; UNIONS_1; IN_DIFF; TAUT `a /\ b /\ ~a <=> F`;
      GSYM trivial_limit] THEN
    ASM_SMT_TAC[lib_ultrafilter]]);;

let beal_gauss_box_code_top = new_definition
 `(beal_gauss_box_code_top:(beal_gcode)topology) =
    prod_topology
     (product_topology (:B) (\y:B. euclideanreal))
     (product_topology (:(real^2)layout)
        (\L:(real^2)layout.
            product_topology (:idx->B) (\U:idx->B. euclideanreal)))`;;

let BEAL_GAUSS_BOX_CODE_TOP_TOPSPACE = prove
 (`topspace (beal_gauss_box_code_top:(beal_gcode)topology) = (:beal_gcode)`,
  REWRITE_TAC[beal_gauss_box_code_top; TOPSPACE_PROD_TOPOLOGY;
    TOPSPACE_PRODUCT_TOPOLOGY_ALT; TOPSPACE_EUCLIDEANREAL; IN_UNIV;
    EXTENSIONAL_UNIV; SET_RULE `{x:Z | T} = (:Z)`; CROSS_UNIV]);;

let BEAL_GAUSS_BOX_CODE_TOP_LIMIT = prove
 (`!(net:(X)net) (f:X->beal_gcode) l.
        limit beal_gauss_box_code_top f l net <=>
        (!y. ((\c. FST (f c) y) ---> FST l y) net) /\
        (!L U. ((\c. SND (f c) L U) ---> SND l L U) net)`,
  ASM_SIMP_TAC[beal_gauss_box_code_top; LIMIT_PAIRWISE; LIMIT_COMPONENTWISE;
    o_DEF; IN_UNIV; EXTENSIONAL_UNIV; TOPSPACE_PRODUCT_TOPOLOGY_ALT;
    TOPSPACE_EUCLIDEANREAL; IN_ELIM_THM; EVENTUALLY_TRUE; tendsto_real_def]);;

let BEAL_GAUSS_BOX_CODE_TOP_CONTINUOUS = prove
 (`(!y:B. continuous_map (beal_gauss_box_code_top,euclideanreal)
            (\c:beal_gcode. FST c y)) /\
   (!L (U:idx->B). continuous_map (beal_gauss_box_code_top,euclideanreal)
            (\c:beal_gcode. SND c L U))`,
  ASM_SMT_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_ATPOINTOF;
    BEAL_GAUSS_BOX_CODE_TOP_LIMIT; tendsto_real_def]);;

let BEAL_GAUSS_BOX_CODE_RING = prove
 (`!(kb:B ring) (p:beal_pmb).
        beal_cone_pm_ring p = kb
        ==> (!y. FST (beal_gauss_box_code p) y =
                 if y IN ring_carrier kb then beal_cone_pm_av p y else &0) /\
            (!L U. SND (beal_gauss_box_code p) L U =
                   if !x. x IN tr_tensor_layout_fmt L ==> U x IN ring_carrier kb
                   then rh_flex_price_real (beal_cone_pm_price p) L U
                   else &0)`,
  ASM_SIMP_TAC[beal_gauss_box_code]);;

(* The valid prices, up to their codes, form a box (the samples of the box   *)
(* are codes)                                                                *)
let BEAL_GAUSS_EXISTS_VALID_BOX = prove
 (`!(ka:A ring) (kb:B ring) H a (g:B->real).
        rh_cold_price ka H /\ beal_gauss_arena ka kb a
        ==> ?b:(beal_gcode)topology#(beal_gcode->beal_pmb).
              beal_gauss_box ka kb H a b /\
              !p. beal_cone_price_model p /\ beal_cone_pm_ring p = kb /\
                  beal_gauss_box_valid ka H a g p
                  ==> ?s. s IN beal_gauss_box_omega b /\
                          beal_gauss_box_code (beal_gauss_box_lab b s) =
                          beal_gauss_box_code p`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `VS = {p:beal_pmb | beal_cone_price_model p /\
                       beal_cone_pm_ring p = (kb:B ring) /\
                       beal_gauss_box_valid (ka:A ring) H a (g:B->real) p}` THEN
  ABBREV_TAC `cs = IMAGE (beal_gauss_box_code:beal_pmb->beal_gcode) VS` THEN
  ABBREV_TAC
   `lab = \c:beal_gcode. @p:beal_pmb. p IN VS /\ beal_gauss_box_code p = c` THEN
  SUBGOAL_THEN
   `!p:beal_pmb. p IN VS <=>
                 beal_cone_price_model p /\
                 beal_cone_pm_ring p = (kb:B ring) /\
                 beal_gauss_box_valid (ka:A ring) H a (g:B->real) p`
  ASSUME_TAC THENL
   [EXPAND_TAC "VS" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:beal_gcode. c IN cs
                   ==> (lab c:beal_pmb) IN VS /\
                       beal_gauss_box_code (lab c) = c`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:beal_pmb. p IN VS ==> (beal_gauss_box_code p:beal_gcode) IN cs`
  ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(c:beal_gcode) y. c IN cs
          ==> FST c y = if y IN ring_carrier (kb:B ring)
                        then beal_cone_pm_av (lab c:beal_pmb) y else &0) /\
    (!(c:beal_gcode) L U. c IN cs
          ==> SND c L U =
              if !x. x IN tr_tensor_layout_fmt L ==> U x IN ring_carrier kb
              then rh_flex_price_real (beal_cone_pm_price (lab c:beal_pmb)) L U
              else &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_BOX_CODE_RING];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
     is_eq (concl th) && is_var (rand (concl th))))) THEN
  EXISTS_TAC
   `(subtopology beal_gauss_box_code_top (cs:beal_gcode->bool),
     (lab:beal_gcode->beal_pmb))` THEN
  REWRITE_TAC[beal_gauss_box; beal_gauss_box_top; beal_gauss_box_lab;
              beal_gauss_box_omega; TOPSPACE_SUBTOPOLOGY;
              BEAL_GAUSS_BOX_CODE_TOP_TOPSPACE; INTER_UNIV] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[];
    ASM_SMT_TAC[BEAL_GAUSS_BOX_VALID_GOOD];
    ASM_SMT_TAC[BEAL_GAUSS_BOX_VALID_UPPER];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
      BEAL_GAUSS_BOX_CODE_TOP_CONTINUOUS; TOPSPACE_SUBTOPOLOGY];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
      BEAL_GAUSS_BOX_CODE_TOP_CONTINUOUS; TOPSPACE_SUBTOPOLOGY]] THEN
  MATCH_MP_TAC BEAL_GAUSS_COMPACT_SPACE_ULTRAFILTER THEN
  REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; BEAL_GAUSS_BOX_CODE_TOP_TOPSPACE;
              INTER_UNIV] THEN
  X_GEN_TAC `u:(beal_gcode)net` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?c0:beal_gcode. c0 IN cs` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[] `~(!c:beal_gcode. ~(c IN cs)) ==> ?c. c IN cs`) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `eventually (\x:beal_gcode. x IN cs) u` THEN
    ASM_REWRITE_TAC[GSYM trivial_limit] THEN
    ASM_SMT_TAC[lib_ultrafilter];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ka:A ring`; `kb:B ring`; `H:plane_price`;
    `a:beal_arena`; `g:B->real`;
    `\c:beal_gcode. if c IN cs then (lab c:beal_pmb) else lab c0`;
    `u:(beal_gcode)net`] BEAL_GAUSS_BOX_VALID_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:beal_pmb` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `beal_gauss_box_code (q:beal_pmb)` THEN
  ASM_SIMP_TAC[LIMIT_SUBTOPOLOGY; BEAL_GAUSS_BOX_CODE_TOP_LIMIT;
               BEAL_GAUSS_BOX_CODE_RING] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
      EXISTS_TAC
       `\c:beal_gcode. beal_cone_pm_av
           (if c IN cs then (lab c:beal_pmb) else lab c0) (y:B)` THEN
      ASM_SMT_TAC[EVENTUALLY_MONO];
      ASM_SMT_TAC[REALLIM_EVENTUALLY; EVENTUALLY_MONO]];
    REPEAT GEN_TAC THEN
    COND_CASES_TAC THENL
     [ASM_SMT_TAC[REALLIM_TRANSFORM_EVENTUALLY; EVENTUALLY_MONO];
      ASM_SMT_TAC[REALLIM_EVENTUALLY; EVENTUALLY_MONO]]]);;

(* ------------------------------------------------------------------------- *)
(* Thermal samples: dense value groups, bounded absolute values.             *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_BOX_INTEGRAL_LE_ONE = prove
 (`!(ka:A ring) v x.
        field ka /\ nonarchimedean_absolute_value ka v /\
        integral_element (integer_ring,ka) (ring_of_int ka) x
        ==> v x <= &1`,
  ASM_SMT_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_INTEGRAL;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
    NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT]);;

let BEAL_GAUSS_BOX_SAMPLE_AV = prove
 (`!(k:K ring) (ka:A ring) H i t v av price.
        rh_cold_price_sample ka H k i t v av price
        ==> field ka /\ nonarchimedean_absolute_value ka av /\
            absolute_value ka av /\
            rh_flex_price ka av price`,
  ASM_SMT_TAC[rh_cold_price_sample; rh_plane_price; RH_PRICE_FLEX_PRICE;
    RH_FLEX_PRICE_FIELD; RH_FLEX_PRICE_ULTRA;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

let BEAL_GAUSS_SAMPLE_DENSE = prove
 (`!(k:K ring) (ka:A ring) H i t v av price.
        number_field k /\ algebraically_closed_field ka /\
        rh_cold_price ka H /\ ring_homomorphism (k,ka) i /\
        v IN tr_arith_fin_place k /\ &0 < t /\
        rh_cold_price_sample ka H k i t v av price
        ==> !y e. &0 < e
                  ==> ?x. ring_unit ka x /\ abs (log (av x) - y) < e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_BOX_SAMPLE_AV) THEN
  MP_TAC(ISPECL [`k:K ring`; `(INR v):(K->real)+(K->bool)`]
    TR_ARITH_PLACE_EXISTS_ONE_LT_ABV) THEN
  ASM_REWRITE_TAC[TR_ARITH_IN_PLACE; TR_ARITH_PLACE_ABV_FIN] THEN
  ANTS_TAC THENL
   [DISJ2_TAC THEN EXISTS_TAC `v:K->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:K` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `a0 = (i:K->A) y0` THEN
  SUBGOAL_THEN `(a0:A) IN ring_carrier ka` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 < (av:A->real) a0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_cold_price_sample]) THEN
    ASM_SMT_TAC[RPOW_MONO_LT; RPOW_0];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOG_POS_LT) THEN
  MP_TAC(SPEC `log((av:A->real) a0)` (MATCH_MP REAL_ARCH
    (ASSUME `&0 < e`))) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`ka:A ring`; `a0:A`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(av:A->real) z pow n = av (a0:A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (av:A->real) z` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS; REAL_POW_ZERO];
    ALL_TAC] THEN
  ABBREV_TAC `c = log((av:A->real) z)` THEN
  SUBGOAL_THEN `&0 < c /\ c < e` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LMUL_EQ; REAL_LT_MUL_EQ; LOG_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `?m:num. &m * c <= abs y /\ abs y < (&m + &1) * c`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `abs y / c` FLOOR_POS) THEN
    ASM_SMT_TAC[FLOOR;
      REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(av:A->real) (ring_pow ka z m) = av z pow m /\
    &0 < av z pow m /\ log(av z pow m) = &m * c /\
    ring_pow ka (z:A) m IN ring_carrier ka`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL; REAL_POW_LT; LOG_POW;
                 RING_POW];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_UNIT_POW; RING_UNIT_INV; ABSOLUTE_VALUE_INV; LOG_INV;
    FIELD_UNIT; ABSOLUTE_VALUE_0]);;

let BEAL_GAUSS_DENOMINATOR = prove
 (`!(ka:A ring) x.
        field ka /\ ring_char ka = 0 /\
        (!y. y IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I y) /\
        x IN ring_carrier ka
        ==> ?d:int. ~(d = &0) /\
                    integral_element (integer_ring,ka) (ring_of_int ka)
                      (ring_mul ka (ring_of_int ka d) x)`,
  ASM_SMT_TAC[ALGEBRAIC_OVER_PRIME_SUBFIELD_NUM_INTEGRAL_MULTIPLE;
    RING_OF_INT_OF_NUM]);;

let BEAL_GAUSS_SAMPLE_BDD = prove
 (`!(k:K ring) (ka:A ring) H i v d x.
        number_field k /\ field ka /\ ring_char ka = 0 /\
        (!y. y IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I y) /\
        rh_cold_price ka H /\ ring_homomorphism (k,ka) i /\
        v IN tr_arith_fin_place k /\ x IN ring_carrier ka
        ==> ?c. !t av price.
                  &0 < t /\ t <= d /\
                  rh_cold_price_sample ka H k i t v av price
                  ==> av x <= c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ka:A ring`; `x:A`]
    ALGEBRAIC_OVER_PRIME_SUBFIELD_NUM_INTEGRAL_MULTIPLE) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `p = tr_arith_fin_place_abv (k:K ring) v (ring_of_num k n)` THEN
  SUBGOAL_THEN `&0 < p` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT; TR_ARITH_FIN_PLACE_ABV; RING_OF_NUM;
      NUMBER_FIELD_RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  EXISTS_TAC `inv(min p (&1) rpow d)` THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_BOX_SAMPLE_AV) THEN
  MP_TAC(ISPECL [`ka:A ring`; `av:A->real`;
                 `ring_mul ka (ring_of_num ka n) (x:A)`]
    BEAL_GAUSS_BOX_INTEGRAL_LE_ONE) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_OF_NUM] THEN
  SUBGOAL_THEN `(av:A->real) (ring_of_num ka n) = p rpow t` SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_cold_price_sample; RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < p rpow t /\ min p (&1) rpow d <= p rpow t /\
                &0 < min p (&1) rpow d`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_MIN; REAL_LT_01] THEN
    TRANS_TAC REAL_LE_TRANS `min p (&1) rpow t` THEN ASM_SMT_TAC[RPOW_MONO_INV;
      RPOW_LE2];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_TRANS; REAL_MUL_LID; real_div; REAL_LE_RDIV_EQ;
    REAL_LE_INV2]);;

(* ------------------------------------------------------------------------- *)
(* The compact box covering the samples of a range of temperatures.          *)
(* ------------------------------------------------------------------------- *)

let BEAL_GAUSS_BOX_BOT_LE_REAL = prove
 (`!(k:A ring) v w (P:flex_price) Q L TT.
        rh_flex_price k v P /\ rh_flex_price k w Q /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        rh_bot_le (P L TT) (Q L TT)
        ==> rh_flex_price_real P L TT <= rh_flex_price_real Q L TT`,
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL; rh_bot_le; RH_FLEX_PRICE_VAL_EQ_BOT;
    rh_flex_price_real]);;

let BEAL_GAUSS_EXISTS_BOX = prove
 (`!(k:K ring) (ka:A ring) (kb:B ring) H a i v d.
        number_field k /\ algebraically_closed_field ka /\
        ring_char ka = 0 /\
        (!y. y IN ring_carrier ka
             ==> algebraic_over (subfield_generated ka {},ka) I y) /\
        rh_cold_price ka H /\ beal_gauss_arena ka kb a /\
        beal_gauss_extending ka kb a /\
        ring_homomorphism (k,ka) i /\ v IN tr_arith_fin_place k
        ==> ?b:(beal_gcode)topology#(beal_gcode->beal_pmb).
              beal_gauss_box ka kb H a b /\
              !t. &0 < t /\ t <= d
                  ==> beal_gauss_box_covers k ka H a b i v t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
   (GEN `x:A` (SPEC_ALL BEAL_GAUSS_SAMPLE_BDD))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:A->real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:A->real` o
    GEN_REWRITE_RULE I [beal_gauss_extending]) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:B->real`) THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_EXISTS_VALID_BOX) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `b:(beal_gcode)topology#(beal_gcode->beal_pmb)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  REWRITE_TAC[beal_gauss_box_covers] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_BOX_SAMPLE_AV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_cold_price_sample]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`av:A->real`; `price:plane_price`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_GAUSS_SAMPLE_DENSE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:beal_pmb` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_gauss_arena]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:beal_pmb`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[beal_gauss_box_valid; INTEGRAL_ELEMENT_IN_CARRIER;
      BEAL_GAUSS_BOX_BOT_LE_REAL; rh_cold_price; RH_PRICE_FLEX_PRICE;
      BEAL_GAUSS_BOX_INTEGRAL_LE_ONE];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_GAUSS_BOX_LAB; BEAL_GAUSS_BOX_CODE_EQ;
    RING_HOMOMORPHISM_IN_CARRIER]);;

type_invention_error := false;;
