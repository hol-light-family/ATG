(* ========================================================================= *)
(* Bose systems (a label view, rows and taps placed at pairs, the signals    *)
(* requested at the taps), the inductive tap and read rules, tapped reads,   *)
(* embeddings of systems and the basic operations on systems.                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - As for masks (RH/rh_pressure_mask_basic.ml) the index sets are sets    *)
(*    of the universal index type idx: the labels are the carrier of the     *)
(*    label view, the rows a set of idx, the taps a finite set of idx.       *)
(*    Sums, the one-point set, the empty set and products of index sets      *)
(*    are ixsum (ixinl, ixinr, ixcase), {ixunit}, {} and ixprod (ixfst,      *)
(*    ixsnd).                                                                *)
(*  - A Bose system is a record of type (A)rh_bose with constructor RhBose   *)
(*    label x row i loc tap and the accessors rh_bose_label, rh_bose_x       *)
(*    (rows), rh_bose_row, rh_bose_i (taps), rh_bose_loc, rh_bose_tap;       *)
(*    rh_bose_l TT is the label set (the carrier of the label view). Pairs   *)
(*    are real^(2,1)finite_sum (as in RH/rh_pressure_pl_pair.ml); signals    *)
(*    are those of RH/rh_pressure_bose_signal.ml over the coefficient ring   *)
(*    r:A ring, in the ring rh_bose_signals r TT, which abbreviates          *)
(*    rh_signal_ring r (rh_bose_l TT) (rh_bose_x TT); rh_bose_weights k TT   *)
(*    is the ring of the weights,                                            *)
(*    rh_bose_weight_ring k (rh_bose_l TT) (rh_bose_x TT). A system is       *)
(*    written TT, not T (T is the constant true).                            *)
(*  - Validity is the predicate rh_bose r TT: finitely many taps, every tap  *)
(*    a signal, and the normal form that row, loc and tap are EXTENSIONAL    *)
(*    on rows and taps (so that two valid systems are equal iff they agree   *)
(*    on their sets: RH_BOSE_EXT of RH/rh_pressure_bose_coeff.ml). That      *)
(*    there are finitely many rows or labels is a separate hypothesis        *)
(*    where it is needed.                                                    *)
(*  - The constructions normalize with RESTRICTION; that they give valid     *)
(*    systems is RH_BOSE_EMPTY, RH_BOSE_ADD_TAPS, ... (one theorem per       *)
(*    construction). The functions of the empty system are (\x. ARB).        *)
(*  - The inductive predicates of the taps and the reads are                 *)
(*    rh_bose_taps r TT z a and rh_bose_read r TT z f; the rule with         *)
(*    rh_view_has assumes that z has values in the carrier on the labels.    *)
(*    The pair of s and a is rh_pair_mk s a, and a combination of pairs is   *)
(*    u % a + v % b.                                                         *)
(*  - That f embeds TT in U is rh_bose_embeds r TT U f with the conjuncts:   *)
(*    equal label sets, f maps the rows of TT into those of U and is         *)
(*    injective on them, then the conditions on the label views, the rows    *)
(*    and the taps.                                                          *)
(*  - The operations that rename variables take the ring:                    *)
(*    rh_bose_add_rows r TT Ys rw, rh_bose_prod r TT U,                      *)
(*    rh_bose_model r Xs rw Is a Am. Adding taps over a set J is             *)
(*    rh_bose_add_taps TT J a z (FINITE J in RH_BOSE_ADD_TAPS). The          *)
(*    pullback along a map f of labels takes the new label set:              *)
(*    rh_bose_comap TT Ms f.                                                 *)
(*  - The model system rh_bose_model r Xs rw Is a Am has the label set       *)
(*    {ixunit} with the label view rh_view_bot {ixunit}; its taps are        *)
(*    rh_signal_lin r {ixunit} Xs Xs (Am i) (rh_signal_var r {ixunit}).      *)
(*  - Typing lemmas for signals and weights stand with the auxiliary         *)
(*    lemmas: constant signals (RH_BOSE_SIGNAL_C_IN), the signals of tap     *)
(*    derivations (RH_BOSE_TAPS_SIGNAL), signals as power series and the     *)
(*    change of their coefficients (RH_TAG_SEPARATE_SIGNAL_POWSER,           *)
(*    _SIGNAL_MAP_EQ), renaming along ixinl (RH_BOSE_REINDEX_SIGNAL_INL,     *)
(*    _WEIGHT_INL), weights as power series (RH_BOSE_GATES_WEIGHT_POWSER),   *)
(*    the homomorphisms of an embedding (RH_TAG_VALID_EMBEDS_HOM,            *)
(*    RH_TAG_GOOD_RENAME_HOM), the eta law of the record                     *)
(*    (RH_BOSE_INCREMENT_ETA). The fields of rh_bose_map and of              *)
(*    rh_bose_place are RH_EXCHANGE_PRESSURE_MAP_FIELDS (a part of it:       *)
(*    RH_BOSE_DOM_MAP_PROJ) and RH_BOSE_MONO_PLACE;                          *)
(*    RH_LOCAL_DATA_SIDES_MAP_CONGR says that rh_bose_map depends only on    *)
(*    the map on the carrier.                                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_view_defs.ml";;
needs "RH/rh_pressure_pl_basic.ml";;
needs "RH/rh_pressure_bose_signal.ml";;
needs "RH/rh_pressure_bose_weight.ml";;
needs "RH/rh_pressure_bose_pricing.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The record type of Bose systems.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_bose_INDUCT,rh_bose_RECURSION = define_type
 "rh_bose = RhBose ((real^2)view) (idx->bool) (idx->real^(2,1)finite_sum)
                   (idx->bool) (idx->real^(2,1)finite_sum)
                   (idx->idx->(idx->num)->A)";;

let rh_bose_label = define
 `rh_bose_label (RhBose lb xs rw is lc tp:(A)rh_bose) = lb`;;

let rh_bose_x = define
 `rh_bose_x (RhBose lb xs rw is lc tp:(A)rh_bose) = xs`;;

let rh_bose_row = define
 `rh_bose_row (RhBose lb xs rw is lc tp:(A)rh_bose) = rw`;;

let rh_bose_i = define
 `rh_bose_i (RhBose lb xs rw is lc tp:(A)rh_bose) = is`;;

let rh_bose_loc = define
 `rh_bose_loc (RhBose lb xs rw is lc tp:(A)rh_bose) = lc`;;

let rh_bose_tap = define
 `rh_bose_tap (RhBose lb xs rw is lc tp:(A)rh_bose) = tp`;;

let rh_bose_l = new_definition
 `rh_bose_l (TT:(A)rh_bose) = rh_view_carrier (rh_bose_label TT)`;;

let rh_bose_signals = new_definition
 `rh_bose_signals (r:A ring) (TT:(A)rh_bose) =
    rh_signal_ring r (rh_bose_l TT) (rh_bose_x TT)`;;

let rh_bose_weights = new_definition
 `rh_bose_weights (k:B ring) (TT:(A)rh_bose) =
    rh_bose_weight_ring k (rh_bose_l TT) (rh_bose_x TT)`;;

let rh_bose = new_definition
 `rh_bose (r:A ring) (TT:(A)rh_bose) <=>
    FINITE (rh_bose_i TT) /\
    EXTENSIONAL (rh_bose_x TT) (rh_bose_row TT) /\
    EXTENSIONAL (rh_bose_i TT) (rh_bose_loc TT) /\
    EXTENSIONAL (rh_bose_i TT) (rh_bose_tap TT) /\
    (!i. i IN rh_bose_i TT
         ==> rh_bose_tap TT i IN
             ring_carrier (rh_bose_signals r TT))`;;

(* ------------------------------------------------------------------------- *)
(* Taps and reads.                                                           *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_TAPS_RULES,RH_BOSE_TAPS_INDUCT,RH_BOSE_TAPS_CASES =
 new_inductive_definition
 `(!i. i IN rh_bose_i TT
       ==> rh_bose_taps (r:A ring) (TT:(A)rh_bose) (rh_bose_tap TT i)
                        (rh_bose_loc TT i)) /\
  (!x. x IN rh_bose_x TT
       ==> rh_bose_taps r TT (rh_signal_var r (rh_bose_l TT) x)
                        (rh_bose_row TT x)) /\
  (!(z:idx->A) s.
       (!l. l IN rh_bose_l TT ==> z l IN ring_carrier r) /\
       rh_view_has (rh_view_center (rh_bose_label TT)) s z
       ==> rh_bose_taps r TT (rh_signal_c r (rh_bose_l TT) z)
                        (rh_pair_mk s (&0))) /\
  (!a. rh_bose_taps r TT
         (ring_0 (rh_bose_signals r TT)) a) /\
  (!x y a. rh_bose_taps r TT x a /\ rh_bose_taps r TT y a
           ==> rh_bose_taps r TT
                 (ring_add (rh_bose_signals r TT) x y)
                 a) /\
  (!x y s a b. rh_bose_taps r TT x (rh_pair_mk s a) /\
               rh_bose_taps r TT y (rh_pair_mk s b)
               ==> rh_bose_taps r TT
                     (ring_mul (rh_bose_signals r TT)
                               x y)
                     (rh_pair_mk s (a + b))) /\
  (!z a b u v. rh_bose_taps r TT z a /\ rh_bose_taps r TT z b /\
               &0 <= u /\ &0 <= v /\ u + v = &1
               ==> rh_bose_taps r TT z (u % a + v % b)) /\
  (!z s a b. rh_bose_taps r TT z (rh_pair_mk s a) /\ b <= a
             ==> rh_bose_taps r TT z (rh_pair_mk s b))`;;

let RH_BOSE_READ_RULES,RH_BOSE_READ_INDUCT,RH_BOSE_READ_CASES =
 new_inductive_definition
 `(!z a. rh_bose_taps r TT z a
         ==> rh_bose_read (r:A ring) (TT:(A)rh_bose) z (rh_pair_pl a)) /\
  (!x y f g. rh_bose_read r TT x f /\ rh_bose_read r TT y g
             ==> rh_bose_read r TT
                   (ring_add (rh_bose_signals r TT) x y)
                   (rh_pl_inf f g)) /\
  (!z f g. rh_bose_read r TT z f /\ rh_bose_read r TT z g
           ==> rh_bose_read r TT z (rh_pl_sup f g)) /\
  (!z f g. rh_bose_read r TT z f /\ rh_pl_le g f
           ==> rh_bose_read r TT z g)`;;

let rh_bose_tapped = new_definition
 `rh_bose_tapped (r:A ring) (TT:(A)rh_bose) (z:idx->(idx->num)->A) (f:pl) <=>
    rh_pl_cvx f /\
    !a. rh_pl_le (rh_pair_pl a) f ==> rh_bose_taps r TT z a`;;

let rh_bose_embeds = new_definition
 `rh_bose_embeds (r:A ring) (TT:(A)rh_bose) (U:(A)rh_bose) (f:idx->idx) <=>
    rh_bose_l U = rh_bose_l TT /\
    (!x. x IN rh_bose_x TT ==> f x IN rh_bose_x U) /\
    (!x y. x IN rh_bose_x TT /\ y IN rh_bose_x TT /\ f x = f y ==> x = y) /\
    rh_view_le (rh_view_center (rh_bose_label TT))
               (rh_view_center (rh_bose_label U)) /\
    (!x. x IN rh_bose_x TT ==> rh_bose_row U (f x) = rh_bose_row TT x) /\
    (!i. i IN rh_bose_i TT
         ==> rh_bose_taps r U
               (rh_signal_rename r (rh_bose_l TT) f (rh_bose_tap TT i))
               (rh_bose_loc TT i))`;;

(* ------------------------------------------------------------------------- *)
(* Operations.                                                               *)
(* ------------------------------------------------------------------------- *)

let rh_bose_empty = new_definition
 `rh_bose_empty (V:(real^2)view) =
    (RhBose V {} (\x. ARB) {} (\i. ARB) (\i. ARB):(A)rh_bose)`;;

let rh_bose_add_taps = new_definition
 `rh_bose_add_taps (TT:(A)rh_bose) (J:idx->bool)
                   (a:idx->real^(2,1)finite_sum) (z:idx->idx->(idx->num)->A) =
    RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT)
           (ixsum (rh_bose_i TT) J)
           (RESTRICTION (ixsum (rh_bose_i TT) J) (ixcase (rh_bose_loc TT) a))
           (RESTRICTION (ixsum (rh_bose_i TT) J) (ixcase (rh_bose_tap TT) z))`;;

let rh_bose_add_tap = new_definition
 `rh_bose_add_tap (TT:(A)rh_bose) (a:real^(2,1)finite_sum)
                  (z:idx->(idx->num)->A) =
    rh_bose_add_taps TT {ixunit} (\j. a) (\j. z)`;;

let rh_bose_add_rows = new_definition
 `rh_bose_add_rows (r:A ring) (TT:(A)rh_bose) (Ys:idx->bool)
                   (rw:idx->real^(2,1)finite_sum) =
    RhBose (rh_bose_label TT) (ixsum (rh_bose_x TT) Ys)
           (RESTRICTION (ixsum (rh_bose_x TT) Ys) (ixcase (rh_bose_row TT) rw))
           (rh_bose_i TT) (rh_bose_loc TT)
           (RESTRICTION (rh_bose_i TT)
              (\i. rh_signal_rename r (rh_bose_l TT) ixinl (rh_bose_tap TT i)))`;;

let rh_bose_map = new_definition
 `rh_bose_map (TT:(A)rh_bose) (h:A->B) =
    (RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT)
            (rh_bose_i TT) (rh_bose_loc TT)
            (RESTRICTION (rh_bose_i TT)
               (\i. rh_signal_map (rh_bose_l TT) h (rh_bose_tap TT i)))
     :(B)rh_bose)`;;

let rh_bose_comap = new_definition
 `rh_bose_comap (TT:(A)rh_bose) (Ms:idx->bool) (f:idx->idx) =
    RhBose (rh_view_comap Ms (rh_bose_label TT) f) (rh_bose_x TT) (rh_bose_row TT)
           (rh_bose_i TT) (rh_bose_loc TT)
           (RESTRICTION (rh_bose_i TT)
              (\i. rh_signal_comap Ms f (rh_bose_tap TT i)))`;;

let rh_bose_set_label = new_definition
 `rh_bose_set_label (TT:(A)rh_bose) (V:(real^2)view) =
    RhBose V (rh_bose_x TT) (rh_bose_row TT) (rh_bose_i TT) (rh_bose_loc TT)
           (rh_bose_tap TT)`;;

let rh_bose_prod = new_definition
 `rh_bose_prod (r:A ring) (TT:(A)rh_bose) (U:(A)rh_bose) =
    RhBose (rh_view_prod (rh_bose_label TT) (rh_bose_label U))
           (ixsum (rh_bose_x TT) (rh_bose_x U))
           (RESTRICTION (ixsum (rh_bose_x TT) (rh_bose_x U))
              (ixcase (rh_bose_row TT) (rh_bose_row U)))
           (ixsum (rh_bose_i TT) (rh_bose_i U))
           (RESTRICTION (ixsum (rh_bose_i TT) (rh_bose_i U))
              (ixcase (rh_bose_loc TT) (rh_bose_loc U)))
           (RESTRICTION (ixsum (rh_bose_i TT) (rh_bose_i U))
              (ixcase
                (\i. rh_signal_comap (ixprod (rh_bose_l TT) (rh_bose_l U)) ixfst
                       (rh_signal_rename r (rh_bose_l TT) ixinl (rh_bose_tap TT i)))
                (\i. rh_signal_comap (ixprod (rh_bose_l TT) (rh_bose_l U)) ixsnd
                       (rh_signal_rename r (rh_bose_l U) ixinr
                          (rh_bose_tap U i)))))`;;

let rh_bose_place = new_definition
 `rh_bose_place (TT:(A)rh_bose) (rw:idx->real^(2,1)finite_sum)
                (a:idx->real^(2,1)finite_sum) =
    RhBose (rh_bose_label TT) (rh_bose_x TT) (RESTRICTION (rh_bose_x TT) rw)
           (rh_bose_i TT) (RESTRICTION (rh_bose_i TT) a) (rh_bose_tap TT)`;;

let rh_bose_model = new_definition
 `rh_bose_model (r:A ring) (Xs:idx->bool) (rw:idx->real^(2,1)finite_sum)
                (Is:idx->bool) (a:idx->real^(2,1)finite_sum) (Am:idx->idx->A) =
    RhBose (rh_view_bot {ixunit}) Xs (RESTRICTION Xs rw) Is (RESTRICTION Is a)
           (RESTRICTION Is
              (\i. rh_signal_lin r {ixunit} Xs Xs (Am i)
                     (rh_signal_var r {ixunit})))`;;

(* ------------------------------------------------------------------------- *)
(* The constructions give valid systems.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Auxiliary: EXTENSIONAL in application form, unfolding of systems, and     *)
(* typing lemmas for signals and weights.                                    *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_EXTENSIONAL_LEMMA = prove
 (`!s (f:A->B). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
  REWRITE_TAC[GSYM IN_EXTENSIONAL] THEN REWRITE_TAC[IN]);;

let RH_BOSE_INCREMENT_ETA = prove
 (`!TT:(A)rh_bose.
        RhBose (rh_bose_label TT) (rh_bose_x TT) (rh_bose_row TT) (rh_bose_i TT)
               (rh_bose_loc TT) (rh_bose_tap TT) = TT`,
  MATCH_MP_TAC rh_bose_INDUCT THEN
  REWRITE_TAC[rh_bose_label; rh_bose_x; rh_bose_row; rh_bose_i; rh_bose_loc;
    rh_bose_tap]);;

let RH_BOSE_UNFOLD_TAC =
  REWRITE_TAC[rh_bose; rh_bose_signals; rh_bose_l; rh_bose_label; rh_bose_x;
              rh_bose_row; rh_bose_i; rh_bose_loc; rh_bose_tap;
              RH_BOSE_EXTENSIONAL_LEMMA];;

let RH_BOSE_COMAP_RENAME_LEMMA = prove
 (`!(r:A ring) (Ls:L->bool) (Ns:N->bool) (Xs:X->bool) (Ys:Y->bool) g f z.
        (!l. l IN Ns ==> g l IN Ls) /\ (!x. x IN Xs ==> f x IN Ys) /\
        z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_signal_comap Ns g (rh_signal_rename r Ls f z) IN
            ring_carrier (rh_signal_ring r Ns Ys)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:L->bool) (Ys:Y->bool)` THEN
  ASM_SIMP_TAC[RH_SIGNAL_COMAP] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:L->bool) (Xs:X->bool)` THEN
  ASM_SIMP_TAC[RH_SIGNAL_RENAME]);;

let RH_BOSE_SIGNAL_C_IN = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) z.
        (!l. l IN Ls ==> z l IN ring_carrier r)
        ==> rh_signal_c r Ls z IN ring_carrier (rh_signal_ring r Ls Xs)`,
  ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM; rh_signal_c; RH_BOSE_EXTENSIONAL_LEMMA;
    RESTRICTION; POLY_CONST]);;

let RH_BOSE_TAPS_SIGNAL = prove
 (`!(r:A ring) TT x a.
        rh_bose r TT /\ rh_bose_taps r TT x a
        ==> x IN ring_carrier (rh_bose_signals r TT)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC RH_BOSE_TAPS_INDUCT THEN
  ASM_SMT_TAC[rh_bose; RING_0; RING_ADD; RING_MUL; rh_bose_signals; RH_SIGNAL_VAR;
    RH_BOSE_SIGNAL_C_IN]);;

let RH_TAG_SEPARATE_SIGNAL_POWSER = prove
 (`!(k:B ring) (Ls:idx->bool) (Xs:idx->bool) z l.
        z IN ring_carrier (rh_signal_ring k Ls Xs) /\ l IN Ls
        ==> z l IN ring_carrier (powser_ring k (:idx))`,
  ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM; POLY_RING_CLAUSES; POWSER_RING_CLAUSES;
    SUBSET_UNIV; RING_POLYNOMIAL_IMP_POWERSERIES]);;

let RH_TAG_SEPARATE_SIGNAL_MAP_EQ = prove
 (`!(r:A ring) (f:A->B) g (Ls:idx->bool) (Xs:idx->bool) z.
        (!a. a IN ring_carrier r ==> f a = g a) /\
        z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_signal_map Ls f z = rh_signal_map Ls g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_signal_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  X_GEN_TAC `m:idx->num` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(z:idx->(idx->num)->A) IN ring_carrier (rh_signal_ring r Ls Xs)` THEN
  ASM_SIMP_TAC[RH_SIGNAL_RING; IN_ELIM_THM; POLY_RING_CLAUSES; ring_polynomial;
    ring_powerseries]);;

let RH_BOSE_REINDEX_SIGNAL_INL = prove
 (`!(r:A ring) (Ls:idx->bool) Xs Ys z.
        z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_signal_rename r Ls ixinl z IN
            ring_carrier (rh_signal_ring r Ls (ixsum Xs Ys))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring) (Ls:idx->bool) (Xs:idx->bool)` THEN
  ASM_SMT_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM]);;

let RH_BOSE_REINDEX_WEIGHT_INL = prove
 (`!(k:B ring) (Ls:idx->bool) Xs Ys w.
        FINITE Xs /\ w IN ring_carrier (rh_bose_weight_ring k Ls Xs)
        ==> rh_bose_weight_rename k Ls ixinl w IN
            ring_carrier (rh_bose_weight_ring k Ls (ixsum Xs Ys))`,
  ASM_SMT_TAC[RH_BOSE_YONEDA_WEIGHT_RENAME_IN; TR_BASIC_IXINL_IN_IXSUM]);;

let RH_BOSE_GATES_WEIGHT_POWSER = prove
 (`!(k:B ring) (TT:(A)rh_bose) w l.
        w IN ring_carrier (rh_bose_weights k TT) /\ l IN rh_bose_l TT
        ==> ring_powerseries k (w l)`,
  ASM_SIMP_TAC[rh_bose_weights; RH_BOSE_WEIGHT_RING; POWSER_RING; IN_ELIM_THM]);;

let RH_TAG_VALID_EMBEDS_HOM = prove
 (`!(r:A ring) TT UU e.
        rh_bose_embeds r TT UU e
        ==> ring_homomorphism (rh_bose_signals r TT,rh_bose_signals r UU)
                              (rh_signal_rename r (rh_bose_l TT) e)`,
  ASM_SMT_TAC[rh_bose_embeds; rh_bose_signals; RH_SIGNAL_RENAME]);;

let RH_TAG_GOOD_RENAME_HOM = prove
 (`!(k:B ring) (TT:(A)rh_bose) UU (r:A ring) e.
        FINITE (rh_bose_x TT) /\ rh_bose_embeds r TT UU e
        ==> ring_homomorphism (rh_bose_weights k TT,rh_bose_weights k UU)
                              (rh_bose_weight_rename k (rh_bose_l TT) e)`,
  ASM_SMT_TAC[rh_bose_embeds; rh_bose_weights; RH_BOSE_WEIGHT_RENAME]);;

let RH_BOSE_EMPTY = prove
 (`!(r:A ring) V. rh_bose r (rh_bose_empty V)`,
  REWRITE_TAC[rh_bose; rh_bose_empty; rh_bose_row;
              rh_bose_i; rh_bose_loc; rh_bose_tap; RH_BOSE_EXTENSIONAL_LEMMA;
              FINITE_EMPTY; NOT_IN_EMPTY]);;

let RH_BOSE_ADD_TAPS = prove
 (`!(r:A ring) TT J a z.
        rh_bose r TT /\ FINITE J /\
        (!j. j IN J
             ==> z j IN ring_carrier
                          (rh_bose_signals r TT))
        ==> rh_bose r (rh_bose_add_taps TT J a z)`,
  REWRITE_TAC[rh_bose_add_taps] THEN RH_BOSE_UNFOLD_TAC THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXSUM; RESTRICTION; TR_BASIC_IN_IXSUM;
    TR_BASIC_IXCASE]);;

let RH_BOSE_ADD_TAP = prove
 (`!(r:A ring) TT a z.
        rh_bose r TT /\
        z IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose r (rh_bose_add_tap TT a z)`,
  ASM_SMT_TAC[rh_bose_add_tap; RH_BOSE_ADD_TAPS; FINITE_SING]);;

let RH_BOSE_ADD_ROWS = prove
 (`!(r:A ring) TT Ys rw. rh_bose r TT ==> rh_bose r (rh_bose_add_rows r TT Ys rw)`,
  REWRITE_TAC[rh_bose_add_rows] THEN RH_BOSE_UNFOLD_TAC THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring)
                (rh_view_carrier (rh_bose_label (TT:(A)rh_bose)))
                (rh_bose_x TT)` THEN
  ASM_SMT_TAC[RH_SIGNAL_RENAME; TR_BASIC_IXINL_IN_IXSUM]);;

let RH_BOSE_MAP = prove
 (`!(r:A ring) (r':B ring) TT h.
        rh_bose r TT /\ ring_homomorphism(r,r') h
        ==> rh_bose r' (rh_bose_map TT h)`,
  REWRITE_TAC[rh_bose_map] THEN RH_BOSE_UNFOLD_TAC THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring)
                (rh_view_carrier (rh_bose_label (TT:(A)rh_bose)))
                (rh_bose_x TT)` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC RH_SIGNAL_MAP THEN ASM_REWRITE_TAC[]);;

let RH_EXCHANGE_PRESSURE_MAP_FIELDS = prove
 (`!(TT:(A)rh_bose) (h:A->B).
        rh_bose_label (rh_bose_map TT h) = rh_bose_label TT /\
        rh_bose_l (rh_bose_map TT h) = rh_bose_l TT /\
        rh_bose_x (rh_bose_map TT h) = rh_bose_x TT /\
        rh_bose_row (rh_bose_map TT h) = rh_bose_row TT /\
        rh_bose_i (rh_bose_map TT h) = rh_bose_i TT /\
        rh_bose_loc (rh_bose_map TT h) = rh_bose_loc TT`,
  REWRITE_TAC[rh_bose_map; rh_bose_label; rh_bose_l; rh_bose_x; rh_bose_row;
              rh_bose_i; rh_bose_loc]);;

let RH_BOSE_DOM_MAP_PROJ = prove
 (`!(TT:(A)rh_bose) (h:A->B).
        rh_bose_label (rh_bose_map TT h) = rh_bose_label TT /\
        rh_bose_x (rh_bose_map TT h) = rh_bose_x TT /\
        rh_bose_i (rh_bose_map TT h) = rh_bose_i TT /\
        rh_bose_l (rh_bose_map TT h) = rh_bose_l TT`,
  REWRITE_TAC[RH_EXCHANGE_PRESSURE_MAP_FIELDS]);;

let RH_LOCAL_DATA_SIDES_MAP_CONGR = prove
 (`!(r:A ring) TT (h:A->B) h'.
        rh_bose r TT /\ (!x. x IN ring_carrier r ==> h x = h' x)
        ==> rh_bose_map TT h = rh_bose_map TT h'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_map; injectivity "rh_bose";
    RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[rh_signal_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `l:idx` THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  X_GEN_TAC `m:idx->num` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `rh_bose (r:A ring) TT` THEN
  ASM_SIMP_TAC[rh_bose; rh_bose_signals; RH_SIGNAL_RING; IN_ELIM_THM;
    POLY_RING_CLAUSES;
    ring_polynomial; ring_powerseries]);;

let RH_BOSE_COMAP = prove
 (`!(r:A ring) TT Ms f.
        rh_bose r TT /\ (!l. l IN Ms ==> f l IN rh_bose_l TT)
        ==> rh_bose r (rh_bose_comap TT Ms f) /\
            rh_bose_l (rh_bose_comap TT Ms f) = Ms`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_comap] THEN RH_BOSE_UNFOLD_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_view_carrier (rh_view_comap Ms (rh_bose_label (TT:(A)rh_bose)) f) = Ms`
  ASSUME_TAC THENL
   [REWRITE_TAC[RH_VIEW_REL_COMAP] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_signal_ring (r:A ring)
                (rh_view_carrier (rh_bose_label (TT:(A)rh_bose)))
                (rh_bose_x TT)` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC RH_SIGNAL_COMAP THEN ASM_REWRITE_TAC[]);;

let RH_BOSE_SET_LABEL = prove
 (`!(r:A ring) TT V.
        rh_bose r TT /\ rh_view_carrier V = rh_bose_l TT
        ==> rh_bose r (rh_bose_set_label TT V)`,
  REWRITE_TAC[rh_bose_set_label] THEN RH_BOSE_UNFOLD_TAC THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let RH_BOSE_PROD = prove
 (`!(r:A ring) TT U.
        rh_bose r TT /\ rh_bose r U
        ==> rh_bose r (rh_bose_prod r TT U) /\
            rh_bose_l (rh_bose_prod r TT U) = ixprod (rh_bose_l TT) (rh_bose_l U)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bose_prod] THEN RH_BOSE_UNFOLD_TAC THEN
  REWRITE_TAC[RH_VIEW_REL_PROD] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; TR_BASIC_FINITE_IXSUM; TR_BASIC_IN_IXSUM] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[TR_BASIC_IXCASE] THEN
  MATCH_MP_TAC RH_BOSE_COMAP_RENAME_LEMMA THENL
   [EXISTS_TAC `rh_bose_x (TT:(A)rh_bose)`;
    EXISTS_TAC `rh_bose_x (U:(A)rh_bose)`] THEN
  ASM_SIMP_TAC[TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_FORALL_IN_IXPROD;
               TR_BASIC_IXPAIR]);;

let RH_BOSE_PLACE = prove
 (`!(r:A ring) TT rw a. rh_bose r TT ==> rh_bose r (rh_bose_place TT rw a)`,
  REWRITE_TAC[rh_bose_place] THEN RH_BOSE_UNFOLD_TAC THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

let RH_BOSE_MONO_PLACE = prove
 (`!(TT:(A)rh_bose) rw a.
        rh_bose_label (rh_bose_place TT rw a) = rh_bose_label TT /\
        rh_bose_l (rh_bose_place TT rw a) = rh_bose_l TT /\
        rh_bose_x (rh_bose_place TT rw a) = rh_bose_x TT /\
        rh_bose_row (rh_bose_place TT rw a) = RESTRICTION (rh_bose_x TT) rw /\
        rh_bose_i (rh_bose_place TT rw a) = rh_bose_i TT /\
        rh_bose_loc (rh_bose_place TT rw a) = RESTRICTION (rh_bose_i TT) a /\
        rh_bose_tap (rh_bose_place TT rw a) = rh_bose_tap TT`,
  REWRITE_TAC[rh_bose_place; rh_bose_label; rh_bose_l; rh_bose_x; rh_bose_row;
              rh_bose_i; rh_bose_loc; rh_bose_tap]);;

let RH_BOSE_MODEL = prove
 (`!(r:A ring) Xs rw Is a Am.
        FINITE Is
        ==> rh_bose r (rh_bose_model r Xs rw Is a Am) /\
            rh_bose_l (rh_bose_model r Xs rw Is a Am) = {ixunit}`,
  REWRITE_TAC[rh_bose_model] THEN RH_BOSE_UNFOLD_TAC THEN
  ASM_SIMP_TAC[RH_VIEW_REL_BOT; RESTRICTION; RH_SIGNAL_LIN]);;
