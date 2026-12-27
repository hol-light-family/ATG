(* ========================================================================= *)
(* Weights used with Bose systems: one multivariate power series for each    *)
(* label, with the pointwise maps rename, map, comap and the product weight  *)
(* of two systems.                                                           *)
(*                                                                           *)
(* Encoding (as for signals, see RH/rh_pressure_bose_signal.ml).             *)
(*  - A power series over r:A ring with variables in a set Xs:X->bool is a   *)
(*    function p:(X->num)->A in ring_carrier(powser_ring r Xs)               *)
(*    (Library/ringtheory.ml); polynomials are power series.                 *)
(*  - Carriers. The weights form the ring                                    *)
(*      rh_bose_weight_ring r Ls Xs = product_ring Ls (\l. powser_ring r Xs) *)
(*    for a label set Ls:L->bool and a variable set Xs:X->bool; its          *)
(*    elements are EXTENSIONAL on Ls (RH_BOSE_WEIGHT_RING gives the carrier  *)
(*    and the operations). The operations take the label set and are         *)
(*    pointwise on it (RESTRICTION). No theorem needs FINITE Ls.             *)
(*  - The renaming of the variables of a power series is rh_mv_rename r f    *)
(*    of the signal file; FINITE Xs is a hypothesis where it is needed (not  *)
(*    for RH_BOSE_WEIGHT_RENAME_ID, RH_BOSE_WEIGHT_PROD_ONE_ONE), and so is  *)
(*    that f maps Xs into Ys.                                                *)
(*  - The maps rename f, map h, comap g (rh_bose_weight_rename, _map,        *)
(*    _comap) are functions on weights; RH_BOSE_WEIGHT_RENAME and            *)
(*    RH_BOSE_WEIGHT_MAP say that the first two are ring homomorphisms. The  *)
(*    map of a power series p by h is h o p.                                 *)
(*  - The product weight is rh_bose_weight_prod r Ns p1 p2 i1 i2 w u, for    *)
(*    a set Ns of pairs of labels with projections p1, p2 and row            *)
(*    injections i1, i2 (Ns = Ls CROSS Ms with FST, SND, INL, INR over       *)
(*    types, or the idx codes ixprod, ixfst, ixsnd, ixinl, ixinr of          *)
(*    Tensor/tr_basic.ml). It is the product of the renamed series pulled    *)
(*    back to the pairs, and it is a weight (RH_BOSE_WEIGHT_PROD).           *)
(*  - The second label type is the type variable M with label set Ms.        *)
(*  - Lemma RH_MV_RENAME_IN_POWSER: rename maps power series to power        *)
(*    series (it uses the RH_MV_... lemmas of the signal file).              *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "RH/rh_pressure_bose_signal.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ring of weights.                                                      *)
(* ------------------------------------------------------------------------- *)

let rh_bose_weight_ring = new_definition
 `rh_bose_weight_ring (r:A ring) (Ls:L->bool) (Xs:X->bool) =
        product_ring Ls (\l. powser_ring r Xs)`;;

let RH_BOSE_WEIGHT_RING = prove
 (`(!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_carrier(rh_bose_weight_ring r Ls Xs) =
        {w | EXTENSIONAL Ls w /\
             !l. l IN Ls ==> w l IN ring_carrier(powser_ring r Xs)}) /\
   (!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_0(rh_bose_weight_ring r Ls Xs) = RESTRICTION Ls (\l. poly_0 r)) /\
   (!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_1(rh_bose_weight_ring r Ls Xs) = RESTRICTION Ls (\l. poly_1 r)) /\
   (!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_neg(rh_bose_weight_ring r Ls Xs) =
        \w. RESTRICTION Ls (\l. poly_neg r (w l))) /\
   (!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_add(rh_bose_weight_ring r Ls Xs) =
        \w1 w2. RESTRICTION Ls (\l. poly_add r (w1 l) (w2 l))) /\
   (!(r:A ring) (Ls:L->bool) (Xs:X->bool).
        ring_mul(rh_bose_weight_ring r Ls Xs) =
        \w1 w2. RESTRICTION Ls (\l. poly_mul r (w1 l) (w2 l)))`,
  REWRITE_TAC[rh_bose_weight_ring; PRODUCT_RING; POWSER_RING_CLAUSES;
              cartesian_product]);;

let RH_BOSE_WEIGHT_RING_APPLY = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) w l.
        w IN ring_carrier(rh_bose_weight_ring r Ls Xs) /\ l IN Ls
        ==> w l IN ring_carrier(powser_ring r Xs)`,
  SIMP_TAC[RH_BOSE_WEIGHT_RING; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Rename rows, change coefficients, pull back on labels.                    *)
(* ------------------------------------------------------------------------- *)

let rh_bose_weight_rename = new_definition
 `rh_bose_weight_rename (r:A ring) (Ls:L->bool) (f:X->Y) (w:L->(X->num)->A) =
        RESTRICTION Ls (\l. rh_mv_rename r f (w l))`;;

let RH_BOSE_WEIGHT_RENAME = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (Ys:Y->bool) f.
        FINITE Xs /\ (!x. x IN Xs ==> f x IN Ys)
        ==> ring_homomorphism(rh_bose_weight_ring r Ls Xs,
                              rh_bose_weight_ring r Ls Ys)
                             (rh_bose_weight_rename r Ls f)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_bose_weight_rename; rh_bose_weight_ring] THEN
  ASM_SIMP_TAC[RH_SIGNAL_PRODUCT_HOM; ETA_AX; RH_MV_RENAME_POWSER_HOM]);;

let RH_BOSE_YONEDA_WEIGHT_RENAME_IN = prove
 (`!(k:B ring) (Ls:L->bool) (Xs:X->bool) (Ys:Y->bool) f w.
        FINITE Xs /\ (!x. x IN Xs ==> f x IN Ys) /\
        w IN ring_carrier (rh_bose_weight_ring k Ls Xs)
        ==> rh_bose_weight_rename k Ls f w IN
            ring_carrier (rh_bose_weight_ring k Ls Ys)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rh_bose_weight_ring (k:B ring) (Ls:L->bool) (Xs:X->bool)` THEN
  ASM_SIMP_TAC[RH_BOSE_WEIGHT_RENAME]);;

let RH_BOSE_WEIGHT_RENAME_APPLY = prove
 (`!(r:A ring) (Ls:L->bool) (f:X->Y) (w:L->(X->num)->A) l.
        l IN Ls ==> rh_bose_weight_rename r Ls f w l = rh_mv_rename r f (w l)`,
  SIMP_TAC[rh_bose_weight_rename; RESTRICTION]);;

let rh_bose_weight_map = new_definition
 `rh_bose_weight_map (Ls:L->bool) (h:A->B) (w:L->(X->num)->A) =
        RESTRICTION Ls (\l. h o w l)`;;

let RH_BOSE_WEIGHT_MAP = prove
 (`!(r:A ring) (r':B ring) (Ls:L->bool) (Xs:X->bool) h.
        ring_homomorphism(r,r') h
        ==> ring_homomorphism(rh_bose_weight_ring r Ls Xs,
                              rh_bose_weight_ring r' Ls Xs)
                             (rh_bose_weight_map Ls h)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  ASM_SIMP_TAC[rh_bose_weight_map; rh_bose_weight_ring; RH_SIGNAL_PRODUCT_HOM;
    RING_HOMOMORPHISM_POWSER_RINGS]);;

let RH_BOSE_WEIGHT_MAP_APPLY = prove
 (`!(Ls:L->bool) (h:A->B) (w:L->(X->num)->A) l.
        l IN Ls ==> rh_bose_weight_map Ls h w l = h o w l`,
  SIMP_TAC[rh_bose_weight_map; RESTRICTION]);;

let rh_bose_weight_comap = new_definition
 `rh_bose_weight_comap (Ms:M->bool) (g:M->L) (w:L->(X->num)->A) =
        RESTRICTION Ms (\l. w (g l))`;;

let RH_BOSE_WEIGHT_COMAP_APPLY = prove
 (`!(Ms:M->bool) (g:M->L) (w:L->(X->num)->A) l.
        l IN Ms ==> rh_bose_weight_comap Ms g w l = w (g l)`,
  SIMP_TAC[rh_bose_weight_comap; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Composition laws.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_WEIGHT_RENAME_ID = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) w.
        w IN ring_carrier(rh_bose_weight_ring r Ls Xs)
        ==> rh_bose_weight_rename r Ls I w = w`,
  REWRITE_TAC[rh_bose_weight_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
              POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
  ASM_SMT_TAC[rh_bose_weight_rename; RESTRICTION_UNIQUE; RH_MV_RENAME_ID]);;

let RH_BOSE_WEIGHT_RENAME_RENAME = prove
 (`!(r:A ring) (Ls:L->bool) (Xs:X->bool) (f:X->Y) (g:Y->Z) w.
        FINITE Xs /\ w IN ring_carrier(rh_bose_weight_ring r Ls Xs)
        ==> rh_bose_weight_rename r Ls g (rh_bose_weight_rename r Ls f w) =
            rh_bose_weight_rename r Ls (g o f) w`,
  REWRITE_TAC[rh_bose_weight_ring; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
              POWSER_RING_CLAUSES; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_bose_weight_rename; RESTRICTION_EXTENSION; RESTRICTION] THEN
  ASM_SMT_TAC[RH_MV_RENAME_RENAME; RH_MV_RENAME_FF_POWSER]);;

(* ------------------------------------------------------------------------- *)
(* Product weight for systems with independent labels and rows.              *)
(* ------------------------------------------------------------------------- *)

let rh_bose_weight_prod = new_definition
 `rh_bose_weight_prod (r:A ring) (Ns:N->bool) (p1:N->L) (p2:N->M)
                      (i1:X->Z) (i2:Y->Z) (w:L->(X->num)->A)
                      (u:M->(Y->num)->A) =
        RESTRICTION Ns (\l. poly_mul r (rh_mv_rename r i1 (w (p1 l)))
                                       (rh_mv_rename r i2 (u (p2 l))))`;;

let RH_MV_RENAME_IN_POWSER = prove
 (`!(r:A ring) (Xs:X->bool) (Ys:Y->bool) f p.
        (!x. x IN Xs ==> f x IN Ys) /\ p IN ring_carrier(powser_ring r Xs)
        ==> rh_mv_rename r f p IN ring_carrier(powser_ring r Ys)`,
  REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[RH_MV_RENAME_POWERSERIES] THEN
  TRANS_TAC SUBSET_TRANS `IMAGE (f:X->Y) (poly_vars r (p:(X->num)->A))` THEN
  REWRITE_TAC[RH_MV_RENAME_POLY_VARS] THEN ASM SET_TAC[]);;

let RH_BOSE_WEIGHT_PROD = prove
 (`!(r:A ring) (Ls:L->bool) (Ms:M->bool) (Ns:N->bool) (Xs:X->bool)
    (Ys:Y->bool) (Zs:Z->bool) p1 p2 i1 i2 w u.
        FINITE Xs /\ FINITE Ys /\
        (!l. l IN Ns ==> p1 l IN Ls /\ p2 l IN Ms) /\
        (!x. x IN Xs ==> i1 x IN Zs) /\ (!y. y IN Ys ==> i2 y IN Zs) /\
        w IN ring_carrier(rh_bose_weight_ring r Ls Xs) /\
        u IN ring_carrier(rh_bose_weight_ring r Ms Ys)
        ==> rh_bose_weight_prod r Ns p1 p2 i1 i2 w u IN
            ring_carrier(rh_bose_weight_ring r Ns Zs)`,
  REWRITE_TAC[rh_bose_weight_prod; rh_bose_weight_ring; PRODUCT_RING;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; RING_MUL; POWSER_RING_CLAUSES;
    RH_MV_RENAME_IN_POWSER]);;

let RH_BOSE_WEIGHT_PROD_ONE_ONE = prove
 (`!(r:A ring) (Ls:L->bool) (Ms:M->bool) (Ns:N->bool) (Xs:X->bool)
    (Ys:Y->bool) (Zs:Z->bool) p1 p2 i1 i2.
        (!l. l IN Ns ==> p1 l IN Ls /\ p2 l IN Ms)
        ==> rh_bose_weight_prod r Ns p1 p2 i1 i2
              (ring_1 (rh_bose_weight_ring r Ls Xs))
              (ring_1 (rh_bose_weight_ring r Ms Ys)) =
            ring_1 (rh_bose_weight_ring r Ns Zs)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_weight_prod; rh_bose_weight_ring; PRODUCT_RING;
              POWSER_RING_CLAUSES; RESTRICTION_EXTENSION] THEN
  ASM_SMT_TAC[RESTRICTION; poly_1; RH_MV_RENAME_CONST; RING_1; POLY_MUL_LID;
    RING_POWERSERIES_1]);;
