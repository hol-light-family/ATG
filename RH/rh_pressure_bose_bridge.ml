(* ========================================================================= *)
(* From the sector kernel law to Bose pressure comparisons. Signals as       *)
(* power series over the pricing field (rh_bose_series), single-copy         *)
(* coefficients (rh_bose_entry), the priced graded array (rh_bose_table),    *)
(* the placement of the degree legs (rh_bose_seat) and the branching, pull   *)
(* and copy comparison rules (RH_BOSE_PRESS_LE_BRANCH, _PULL, _COPY).        *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_coeff.ml, RH/rh_pressure_sector_law.ml).    *)
(*  - The series of a signal z at a label l is rh_bose_series pr l z =       *)
(*    rh_pricing_map pr o z l (polynomials and power series have one         *)
(*    type); RH_BOSE_SERIES_DEF relates it to rh_signal_map. The constant    *)
(*    series and the variables are poly_const k and poly_var k; renaming     *)
(*    is rh_mv_rename.                                                       *)
(*  - The entries, the table and the seat are rh_bose_entry r k TT pr w l    *)
(*    d, rh_bose_table r k TT pr t w, rh_bose_seat TT (the degree view of    *)
(*    the rows and taps at their sites). The degree set and the codings      *)
(*    for a system are rh_bose_degrees TT, rh_bose_deg_code TT and           *)
(*    rh_bose_deg_decode TT.                                                 *)
(*  - The graded law is not a hypothesis: the branch rule cites the          *)
(*    theorem RH_GRADED_LAW (RH/rh_pressure_sector_proof.ml) at the field    *)
(*    type of the pricing. The index type of the branches is a type          *)
(*    variable J, and the sum over it is ring_sum k (:J), with the           *)
(*    finiteness of the support as a hypothesis. The views on pairs of       *)
(*    degrees are views on pairs of codes; the pullback of a seat along f    *)
(*    is rh_view_comap of the carrier of the domain view along f read on     *)
(*    codes; purity over r is rh_view_pure r.                                *)
(*  - The hypotheses of the rules say that the systems are valid with the    *)
(*    same label set, finitely many labels and rows, weights in              *)
(*    rh_bose_weights, that the requests map degrees to degrees and that     *)
(*    the multipliers take values in the carrier of r.                       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_coeff.ml";;
needs "RH/rh_pressure_sector_law.ml";;
needs "Tensor/rh_price_view_pure.ml";;
needs "RH/rh_pressure_sector_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Coefficient formulas.                                                     *)
(* ------------------------------------------------------------------------- *)

let rh_bose_series = new_definition
 `rh_bose_series (pr:pricing) (l:L) (z:L->(X->num)->A) = rh_pricing_map pr o z l`;;

let RH_BOSE_SERIES_DEF = prove
 (`!(pr:pricing)
    (Ls:L->bool) l (z:L->(X->num)->A).
        l IN Ls
        ==> rh_bose_series pr l z = rh_signal_map Ls (rh_pricing_map pr) z l`,
  SIMP_TAC[rh_bose_series; RH_SIGNAL_MAP_APPLY]);;

let RH_BOSE_GATES_SERIES_HOM = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (Ls:L->bool) (Xs:X->bool) l.
        rh_pricing r k pr /\ l IN Ls
        ==> ring_homomorphism (rh_signal_ring r Ls Xs,poly_ring k Xs)
                              (rh_bose_series pr l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_bose_series (pr:pricing)
                   (l:L) =
    (\x:L->(X->num)->B. x l) o rh_signal_map Ls (rh_pricing_map pr)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; o_THM; RH_BOSE_SERIES_DEF];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `rh_signal_ring (k:B ring) (Ls:L->bool) (Xs:X->bool)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_SIGNAL_MAP; rh_pricing];
    ASM_SIMP_TAC[rh_signal_ring; RING_HOMOMORPHISM_PRODUCT_PROJECTION]]);;

let RH_BOSE_GATES_SERIES_IN = prove
 (`!(r:A ring) (k:B ring)
    (pr:pricing)
    (Ls:L->bool) (Xs:X->bool) l z.
        rh_pricing r k pr /\ l IN Ls /\ z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_bose_series pr l z IN ring_carrier (poly_ring k Xs) /\
            ring_powerseries k (rh_bose_series pr l z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rh_bose_series
                  (pr:pricing)
                  (l:L) (z:L->(X->num)->A) IN ring_carrier (poly_ring k Xs)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN ASM_MESON_TAC[RH_BOSE_GATES_SERIES_HOM];
      ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `rh_bose_series
                  (pr:pricing)
                  (l:L) (z:L->(X->num)->A) IN ring_carrier (poly_ring k Xs)` THEN
  SIMP_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_IMP_POWERSERIES]);;

let RH_BOSE_GATES_SIGNAL_SERIES = prove
 (`!(r:A ring) (k:B ring) (TT:(A)rh_bose)
    (pr:pricing) l x.
        rh_pricing r k pr /\ l IN rh_bose_l TT /\
        x IN ring_carrier (rh_bose_signals r TT)
        ==> rh_bose_series pr l x IN ring_carrier (poly_ring k (rh_bose_x TT)) /\
            ring_powerseries k (rh_bose_series pr l x)`,
  ASM_SMT_TAC[rh_bose_signals; RH_BOSE_GATES_SERIES_IN]);;

let RH_BOSE_SERIES_C = prove
 (`!(r:A ring) (k:B ring) pr (Ls:L->bool) l z.
        rh_pricing r k pr /\ l IN Ls /\ z l IN ring_carrier r
        ==> rh_bose_series pr l (rh_signal_c r Ls z:L->(X->num)->A) =
            poly_const k (rh_pricing_map pr (z l))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_bose_series; RH_SIGNAL_C_APPLY] THEN
  ASM_SMT_TAC[FUN_EQ_THM; o_THM; poly_const; RING_HOMOMORPHISM_0; rh_pricing]);;

let RH_BOSE_SERIES_VAR = prove
 (`!(r:A ring) (k:B ring) pr (Ls:L->bool) l (x:X).
        rh_pricing r k pr /\ l IN Ls
        ==> rh_bose_series pr l (rh_signal_var r Ls x) = poly_var k x`,
  ASM_SMT_TAC[rh_bose_series; RH_SIGNAL_VAR_APPLY; POLY_COMPOSE_HOMOMORPHISM_VAR; rh_pricing]);;

let RH_BOSE_SERIES_RENAME = prove
 (`!(r:A ring) (k:B ring) pr (Ls:L->bool) (Xs:X->bool) l (f:X->Y) z.
        rh_pricing r k pr /\ FINITE Xs /\
        z IN ring_carrier (rh_signal_ring r Ls Xs) /\ l IN Ls
        ==> rh_bose_series pr l (rh_signal_rename r Ls f z) =
            rh_mv_rename k f (rh_bose_series pr l z)`,
  ASM_SIMP_TAC[rh_pricing; rh_bose_series; RH_SIGNAL_RENAME_APPLY; RH_SIGNAL_RING; IN_ELIM_THM;
    POLY_RING_CLAUSES; RH_MV_RENAME_MAP; ring_polynomial; ring_powerseries; RH_MV_RENAME_FF_POLY]);;

let rh_bose_degrees = new_definition
 `rh_bose_degrees (TT:(A)rh_bose) =
    rh_graded_degs (rh_bose_x TT) (rh_bose_i TT)`;;

let rh_bose_deg_code = new_definition
 `rh_bose_deg_code (TT:(A)rh_bose) (d:(idx->num)#(idx->num)) =
    rh_graded_deg_code (rh_bose_x TT) (rh_bose_i TT) d`;;

let rh_bose_deg_decode = new_definition
 `rh_bose_deg_decode (TT:(A)rh_bose) (c:idx) =
    rh_graded_deg_decode (rh_bose_x TT) (rh_bose_i TT) c`;;

let rh_bose_entry = new_definition
 `rh_bose_entry (r:A ring) (k:B ring) (TT:(A)rh_bose)
     (pr:pricing)
     (w:idx->(idx->num)->B) (l:idx) (d:(idx->num)#(idx->num)) =
    poly_mul k (w l) (rh_bose_series pr l (rh_bose_powers r TT (SND d)))
             (FST d)`;;

let rh_bose_table = new_definition
 `rh_bose_table (r:A ring) (k:B ring) (TT:(A)rh_bose)
     (pr:pricing)
     (t:real) (w:idx->(idx->num)->B) =
    RhGraded (rh_bose_label TT) (rh_bose_x TT)
             (\x. rh_pair_site (rh_bose_row TT x))
             (rh_bose_i TT) (\i. rh_pair_site (rh_bose_loc TT i))
             (rh_bose_score TT t) (\l d. rh_bose_entry r k TT pr w l d)`;;

let RH_BOSE_MONO_PLACE_ENTRY = prove
 (`!(r:A ring) (k:B ring) TT pr w rw a.
        rh_bose_entry r k (rh_bose_place TT rw a) pr w =
        rh_bose_entry r k TT pr w`,
  REWRITE_TAC[FUN_EQ_THM; rh_bose_entry; rh_bose_powers; rh_bose_signals;
              RH_BOSE_MONO_PLACE]);;

let RH_BOSE_BRIDGE_PRESSURE_CONGR = prove
 (`!(k:A ring) P a b.
        rh_graded_label b = rh_graded_label a /\
        rh_graded_x b = rh_graded_x a /\ rh_graded_row b = rh_graded_row a /\
        rh_graded_i b = rh_graded_i a /\ rh_graded_tap b = rh_graded_tap a /\
        rh_graded_score b = rh_graded_score a /\
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        (!l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a
               ==> rh_graded_coeff b l d = rh_graded_coeff a l d)
        ==> rh_graded_pressure k b P = rh_graded_pressure k a P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n d. rh_graded_sector_view (b:(A)rh_graded) n d =
                      rh_graded_sector_view (a:(A)rh_graded) n d`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_graded_sector_view; rh_graded_degree_view]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_graded_degrees (b:(A)rh_graded) = rh_graded_degrees (a:(A)rh_graded) /\
                rh_graded_decode b = rh_graded_decode a`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[rh_graded_degrees; rh_graded_decode; FUN_EQ_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n d z. d IN rh_graded_degrees (a:(A)rh_graded) /\
            z IN rh_view_carrier (rh_graded_sector_view a n d)
            ==> rh_graded_sector (k:A ring) b n d z = rh_graded_sector k a n d z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_graded_sector] THEN
    ASM_SMT_TAC[RING_PRODUCT_EQ; RH_GRADED_DECODE_IN; RH_GRADED_SECTOR_INDEX];
    ALL_TAC] THEN
  REWRITE_TAC[rh_graded_pressure] THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:lib_ereal` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n d. d IN rh_graded_degrees (a:(A)rh_graded)
          ==> (rh_graded_sector_nonzero (k:A ring) b n d <=>
               rh_graded_sector_nonzero k a n d) /\
              rh_graded_rate k b P n d = rh_graded_rate k a P n d`
  (fun th -> MESON_TAC[th]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_graded_sector_nonzero];
    REWRITE_TAC[rh_graded_rate; rh_graded_cost] THEN ASM_SMT_TAC[RH_PRICE_VIEW_API_COST_CONGR]]);;

let RH_BOSE_TABLE_PRESSURE = prove
 (`!(r:A ring) (k:B ring) TT pr t w.
        rh_bose r TT /\ rh_pricing r k pr /\
        FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT)
        ==> rh_graded_pressure k (rh_bose_table r k TT pr t w)
                               (rh_pricing_price pr) =
            rh_bose_press k TT pr t w`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_press] THEN
  MATCH_MP_TAC RH_BOSE_BRIDGE_PRESSURE_CONGR THEN
  REWRITE_TAC[rh_bose_table; rh_bose_graded; rh_graded_label; rh_graded_x; rh_graded_row;
    rh_graded_i; rh_graded_tap; rh_graded_score; rh_graded_coeff; rh_graded_l; rh_graded_degrees;
    rh_bose_map; rh_bose_label; rh_bose_x; rh_bose_row; rh_bose_i; rh_bose_loc] THEN
  REWRITE_TAC[GSYM rh_bose_map; GSYM rh_bose_l] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; rh_bose_score; rh_bose_map; rh_bose_i; rh_bose_x;
                rh_bose_loc; rh_bose_row];
    ASM_MESON_TAC[rh_bose];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_entry] THEN
  ASM_SMT_TAC[RH_BOSE_POWERS_MAP; rh_bose_series; RH_SIGNAL_MAP_APPLY; rh_pricing]);;

let rh_bose_seat = new_definition
 `rh_bose_seat (TT:(A)rh_bose) =
    rh_view_prod
      (rh_graded_place (rh_bose_x TT) (\x. rh_pair_site (rh_bose_row TT x)))
      (rh_graded_place (rh_bose_i TT) (\i. rh_pair_site (rh_bose_loc TT i)))`;;

let RH_BOSE_SEAT_REL = prove
 (`!(TT:(A)rh_bose) s d e.
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT)
        ==> rh_view_carrier (rh_bose_seat TT) =
            IMAGE (rh_bose_deg_code TT) (rh_bose_degrees TT) /\
            (d IN rh_bose_degrees TT /\ e IN rh_bose_degrees TT
             ==> (rh_view_rel (rh_bose_seat TT) s
                    (rh_bose_deg_code TT d) (rh_bose_deg_code TT e) <=>
                  (!x. x IN rh_bose_x TT /\ s = rh_pair_site (rh_bose_row TT x)
                       ==> FST d x = FST e x) /\
                  (!i. i IN rh_bose_i TT /\ s = rh_pair_site (rh_bose_loc TT i)
                       ==> SND d i = SND e i)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `rh_bose_deg_code (TT:(A)rh_bose) =
                rh_graded_deg_code (rh_bose_x TT) (rh_bose_i TT)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; rh_bose_deg_code]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`RhGraded (rh_bose_label (TT:(A)rh_bose)) (rh_bose_x TT)
       (\x. rh_pair_site (rh_bose_row TT x)) (rh_bose_i TT)
       (\i. rh_pair_site (rh_bose_loc TT i)) (\d. &0) (\l d. ARB:A)`;
    `s:real^2`; `d:(idx->num)#(idx->num)`; `e:(idx->num)#(idx->num)`]
   RH_GRADED_DEGREE_VIEW_REL) THEN
  REWRITE_TAC[MESON[rh_graded_code; FUN_EQ_THM]
   `!a:(A)rh_graded. rh_graded_code a =
                     rh_graded_deg_code (rh_graded_x a) (rh_graded_i a)`] THEN
  ASM_SMT_TAC[rh_graded_degree_view; rh_graded_x; rh_graded_i; rh_graded_row; rh_graded_tap;
    rh_graded_degrees; rh_graded_deg_rel; rh_bose_seat; rh_bose_degrees]);;

(* ------------------------------------------------------------------------- *)
(* Kernel comparisons.                                                       *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_BRIDGE_TABLE_FACTS = prove
 (`!(r:A ring) (k:B ring) TT pr t w.
        rh_bose r TT /\ FINITE (rh_bose_l TT) /\ FINITE (rh_bose_x TT)
        ==> rh_graded k (rh_bose_table r k TT pr t w) /\
            rh_graded_label (rh_bose_table r k TT pr t w) = rh_bose_label TT /\
            rh_graded_l (rh_bose_table r k TT pr t w) = rh_bose_l TT /\
            rh_graded_x (rh_bose_table r k TT pr t w) = rh_bose_x TT /\
            rh_graded_i (rh_bose_table r k TT pr t w) = rh_bose_i TT /\
            FINITE (rh_bose_i TT) /\
            rh_graded_degrees (rh_bose_table r k TT pr t w) = rh_bose_degrees TT /\
            rh_graded_degree_view (rh_bose_table r k TT pr t w) = rh_bose_seat TT /\
            rh_graded_decode (rh_bose_table r k TT pr t w) = rh_bose_deg_decode TT /\
            rh_graded_code (rh_bose_table r k TT pr t w) = rh_bose_deg_code TT /\
            rh_graded_coeff (rh_bose_table r k TT pr t w) =
              (\l d. rh_bose_entry r k TT pr w l d) /\
            rh_graded_score (rh_bose_table r k TT pr t w) = rh_bose_score TT t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (rh_bose_i (TT:(A)rh_bose))` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_bose]; ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_bose_table; rh_graded_label; rh_graded_x; rh_graded_i; rh_graded_row;
    rh_graded_tap; rh_graded_coeff; rh_graded_score; rh_graded_l; rh_graded_degrees;
    rh_graded_degree_view; rh_bose_seat; rh_bose_degrees; GSYM rh_bose_l; FUN_EQ_THM;
    rh_graded_decode; rh_bose_deg_decode; rh_graded_code; rh_bose_deg_code; rh_graded] THEN
  CONJ_TAC THENL [REWRITE_TAC[rh_bose_entry; poly_mul; RING_SUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_SCORE_FINITE] THEN
  REWRITE_TAC[rh_graded_deg_add; rh_graded_prod_op; rh_graded_fun_op] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[SUM_ADD] THEN ASM_SMT_TAC[]);;

let RH_BOSE_SEAT_CODE = prove
 (`!(TT:(A)rh_bose) c d.
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_i TT)
        ==> (c IN rh_view_carrier (rh_bose_seat TT)
             ==> rh_bose_deg_decode TT c IN rh_bose_degrees TT /\
                 rh_bose_deg_code TT (rh_bose_deg_decode TT c) = c) /\
            (d IN rh_bose_degrees TT
             ==> rh_bose_deg_decode TT (rh_bose_deg_code TT d) = d)`,
  ASM_SIMP_TAC[RH_BOSE_SEAT_REL; rh_bose_deg_decode; rh_bose_deg_code; rh_bose_degrees;
    RH_GRADED_DEG_CODE; IN_IMAGE]);;

let RH_BOSE_PRESS_LE_BRANCH = prove
 (`!(r:A ring) (k:B ring) pr t TT UU w v
    (req:(idx->num)#(idx->num)->J->(idx->num)#(idx->num)) pick m.
        rh_bose r TT /\ rh_bose r UU /\ rh_pricing r k pr /\
        rh_bose_l UU = rh_bose_l TT /\ FINITE (rh_bose_l TT) /\
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        v IN ring_carrier (rh_bose_weights k UU) /\
        (!e j. e IN rh_bose_degrees UU ==> req e j IN rh_bose_degrees TT) /\
        (!l e j. l IN rh_bose_l TT /\ e IN rh_bose_degrees UU
                 ==> m l e j IN ring_carrier r) /\
        rh_view_le (rh_view_center (rh_bose_label UU))
                   (rh_view_center (rh_bose_label TT)) /\
        (!e j. e IN rh_bose_degrees UU ==> pick (req e j) = j) /\
        rh_view_le
          (rh_view_comap
             (rh_view_carrier (rh_view_prod (rh_bose_seat TT) (rh_bose_seat UU)))
             (rh_bose_seat TT)
             (\p. rh_bose_deg_code TT
                    (req (rh_bose_deg_decode UU (ixsnd p))
                         (pick (rh_bose_deg_decode TT (ixfst p))))))
          (rh_view_prod (rh_bose_seat TT) (rh_bose_seat UU)) /\
        rh_view_pure r
          (rh_view_prod (rh_view_center (rh_bose_label TT))
             (rh_view_prod (rh_bose_seat TT) (rh_bose_seat UU)))
          (\z. m (ixfst z) (rh_bose_deg_decode UU (ixsnd (ixsnd z)))
                 (pick (rh_bose_deg_decode TT (ixfst (ixsnd z))))) /\
        (!l e. l IN rh_bose_l TT /\ e IN rh_bose_degrees UU
               ==> FINITE {j | ~(ring_mul k (rh_bose_entry r k TT pr w l (req e j))
                                   (rh_pricing_map pr (m l e j)) = ring_0 k)}) /\
        (!l e. l IN rh_bose_l TT /\ e IN rh_bose_degrees UU
               ==> rh_bose_entry r k UU pr v l e =
                   ring_sum k (:J)
                     (\j. ring_mul k (rh_bose_entry r k TT pr w l (req e j))
                                     (rh_pricing_map pr (m l e j)))) /\
        (!l e j. l IN rh_bose_l TT /\ e IN rh_bose_degrees UU /\
                 ~(ring_mul k (rh_bose_entry r k TT pr w l (req e j))
                              (rh_pricing_map pr (m l e j)) = ring_0 k)
                 ==> rh_bose_score UU t e <= rh_bose_score TT t (req e j))
        ==> lib_ereal_le (rh_bose_press k UU pr t v) (rh_bose_press k TT pr t w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RH_BOSE_TABLE_PRESSURE] THEN
  MP_TAC(SPEC_ALL RH_BOSE_BRIDGE_TABLE_FACTS) THEN
  MP_TAC(INST [`UU:(A)rh_bose`,`TT:(A)rh_bose`;
               `v:idx->(idx->num)->B`,`w:idx->(idx->num)->B`]
              (SPEC_ALL RH_BOSE_BRIDGE_TABLE_FACTS)) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_pricing]) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier (r:A ring)
         ==> rh_pricing_map pr x IN ring_carrier (k:B ring)) /\
    (!l d. rh_bose_entry r k TT pr w l d IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[rh_bose_entry; poly_mul; RING_SUM; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
     [`rh_bose_table (r:A ring) (k:B ring) TT pr t w`;
      `rh_bose_table (r:A ring) (k:B ring) UU pr t v`;
      `IMAGE (rh_pricing_map pr) (ring_carrier (r:A ring)):B->bool`;
      `\(l:idx) (d:(idx->num)#(idx->num)) (e:(idx->num)#(idx->num)).
         if (req:(idx->num)#(idx->num)->J->(idx->num)#(idx->num)) e
              ((pick:(idx->num)#(idx->num)->J) d) = d
         then rh_pricing_map pr ((m:idx->(idx->num)#(idx->num)->J->A) l e (pick d))
         else ring_0 (k:B ring)`; `&0`] o
     MATCH_MP RH_BOSE_MONO_KERNEL_FIELD o MATCH_MP RH_GRADED_LAW) THEN
  ASM_REWRITE_TAC[LIB_EREAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ISPECL [`b:bool`; `ring_mul (k:B ring) x`] COND_RAND; RING_MUL_RZERO] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FORALL_IN_IMAGE];
    MATCH_MP_TAC RH_VIEW_PURE_CONGR THEN
    EXISTS_TAC
     `\z. ring_mul (k:B ring)
            (if rh_bose_deg_code (TT:(A)rh_bose)
                  ((req:(idx->num)#(idx->num)->J->(idx->num)#(idx->num))
                     (rh_bose_deg_decode (UU:(A)rh_bose) (ixsnd (ixsnd z)))
                     ((pick:(idx->num)#(idx->num)->J)
                        (rh_bose_deg_decode TT (ixfst (ixsnd z))))) =
                ixfst (ixsnd z)
             then ring_1 k else ring_0 k)
            (rh_pricing_map pr
               ((m:idx->(idx->num)#(idx->num)->J->A) (ixfst z)
                  (rh_bose_deg_decode UU (ixsnd (ixsnd z)))
                  (pick (rh_bose_deg_decode TT (ixfst (ixsnd z))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]
        (ISPEC `subring_generated (k:B ring) s` RH_VIEW_PURE_MUL)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]
          (ISPEC `subring_generated (k:B ring) s` RH_VIEW_PURE_EQ)) THEN
        ASM_SMT_TAC[RH_GRADED_DEGREE_VIEW_SEPARATES; rh_view_le; RH_VIEW_REL_COMAP;
          RH_VIEW_REL_PROD];
        MATCH_MP_TAC RH_VIEW_PURE_HOM THEN ASM_SMT_TAC[SUBRING_GENERATED; ring_homomorphism;
          SUBRING_GENERATED_INC; FUN_IN_IMAGE]];
      ALL_TAC] THEN
    REWRITE_TAC[RH_VIEW_REL_PROD; RH_VIEW_REL_CENTER; GSYM rh_bose_l; IMP_CONJ;
      RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    X_GEN_TAC `l:idx` THEN DISCH_TAC THEN ASM_SMT_TAC[RH_BOSE_SEAT_CODE; RING_MUL_LID;
      RING_MUL_LZERO];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE ((req:(idx->num)#(idx->num)->J->(idx->num)#(idx->num)) e)
        {j | ~(ring_mul (k:B ring) (rh_bose_entry (r:A ring) k TT pr w l (req e j))
                 (rh_pricing_map pr ((m:idx->(idx->num)#(idx->num)->J->A) l e j)) =
               ring_0 k)}` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_IMAGE];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
      ASM_SMT_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
    SUBGOAL_THEN
     `{d | d IN rh_bose_degrees (TT:(A)rh_bose) /\
           (req:(idx->num)#(idx->num)->J->(idx->num)#(idx->num)) e
             ((pick:(idx->num)#(idx->num)->J) d) = d} =
      IMAGE (req e) (:J)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[o_DEF];
    ASM_SMT_TAC[]]);;

let RH_BOSE_PRESS_LE_PULL = prove
 (`!(r:A ring) (k:B ring) pr t TT UU w v req m.
        rh_bose r TT /\ rh_bose r UU /\ rh_pricing r k pr /\
        rh_bose_l UU = rh_bose_l TT /\ FINITE (rh_bose_l TT) /\
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        v IN ring_carrier (rh_bose_weights k UU) /\
        (!e. e IN rh_bose_degrees UU ==> req e IN rh_bose_degrees TT) /\
        rh_view_le (rh_view_center (rh_bose_label UU))
                   (rh_view_center (rh_bose_label TT)) /\
        rh_view_le
          (rh_view_comap (rh_view_carrier (rh_bose_seat UU)) (rh_bose_seat TT)
             (\c. rh_bose_deg_code TT (req (rh_bose_deg_decode UU c))))
          (rh_bose_seat UU) /\
        rh_view_pure r
          (rh_view_prod (rh_view_center (rh_bose_label TT)) (rh_bose_seat UU))
          (\z. m (ixfst z) (rh_bose_deg_decode UU (ixsnd z))) /\
        (!l e. l IN rh_bose_l TT /\ e IN rh_bose_degrees UU
               ==> rh_bose_entry r k UU pr v l e =
                   ring_mul k (rh_bose_entry r k TT pr w l (req e))
                              (rh_pricing_map pr (m l e))) /\
        (!l e. l IN rh_bose_l TT /\ e IN rh_bose_degrees UU /\
               ~(ring_mul k (rh_bose_entry r k TT pr w l (req e))
                            (rh_pricing_map pr (m l e)) = ring_0 k)
               ==> rh_bose_score UU t e <= rh_bose_score TT t (req e))
        ==> lib_ereal_le (rh_bose_press k UU pr t v) (rh_bose_press k TT pr t w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:1`,`:J`] RH_BOSE_PRESS_LE_BRANCH) THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `\(e:(idx->num)#(idx->num)) (j:1). (req:(idx->num)#(idx->num)->(idx->num)#(idx->num)) e`;
    `\d:(idx->num)#(idx->num). one`;
    `\(l:idx) (e:(idx->num)#(idx->num)) (j:1). (m:idx->(idx->num)#(idx->num)->A) l e`] THEN
  ASM_REWRITE_TAC[UNIV_1; RING_SUM_SING] THEN
  SUBGOAL_THEN `FINITE (rh_bose_x (TT:(A)rh_bose)) /\ FINITE (rh_bose_i TT) /\
                FINITE (rh_bose_x (UU:(A)rh_bose)) /\ FINITE (rh_bose_i UU)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_bose]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l e. l IN rh_bose_l (TT:(A)rh_bose) /\ e IN rh_bose_degrees (UU:(A)rh_bose)
          ==> (m:idx->(idx->num)#(idx->num)->A) l e IN ring_carrier (r:A ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
      `rh_view_prod (rh_view_center (rh_bose_label (TT:(A)rh_bose))) (rh_bose_seat (UU:(A)rh_bose))`;
      `\z. (m:idx->(idx->num)#(idx->num)->A) (ixfst z) (rh_bose_deg_decode (UU:(A)rh_bose) (ixsnd z))`;
      `ixpair l (rh_bose_deg_code (UU:(A)rh_bose) e)`] RH_VIEW_PURE_IN_CARRIER_LEMMA) THEN
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; RH_VIEW_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD;
      CONJUNCT1(SPEC_ALL RH_VIEW_REL_CENTER); GSYM rh_bose_l; RH_BOSE_SEAT_REL; FUN_IN_IMAGE;
      RH_BOSE_SEAT_CODE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[one];
    ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP; RH_VIEW_REL_PROD];
    MP_TAC(ISPECL [`r:A ring`;
      `rh_view_prod (rh_view_center (rh_bose_label (TT:(A)rh_bose))) (rh_bose_seat (UU:(A)rh_bose))`;
      `rh_view_prod (rh_view_center (rh_bose_label (TT:(A)rh_bose)))
         (rh_view_prod (rh_bose_seat TT) (rh_bose_seat (UU:(A)rh_bose)))`;
      `\z. (m:idx->(idx->num)#(idx->num)->A) (ixfst z) (rh_bose_deg_decode (UU:(A)rh_bose) (ixsnd z))`;
      `\z:idx. ixpair (ixfst z) (ixsnd (ixsnd z))`] RH_VIEW_PURE_PULL) THEN
    ASM_REWRITE_TAC[TR_BASIC_IXPAIR] THEN ASM_SMT_TAC[rh_view_le; RH_VIEW_REL_COMAP;
      RH_VIEW_REL_PROD; RH_VIEW_REL_PROD_PAIR];
    ASM_SMT_TAC[FINITE_SUBSET; UNIV_1; FINITE_SING];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul (k:B ring) (rh_bose_entry (r:A ring) k TT pr w l
         ((req:(idx->num)#(idx->num)->(idx->num)#(idx->num)) e))
        (rh_pricing_map (pr:pricing)
           ((m:idx->(idx->num)#(idx->num)->A) l e)) IN ring_carrier k`
    (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[rh_bose_entry; poly_mul; RING_SUM] THEN
    ASM_MESON_TAC[rh_pricing; RING_HOMOMORPHISM_IN_CARRIER]]);;

let RH_BOSE_PRESS_LE_COPY = prove
 (`!(r:A ring) (k:B ring) pr t TT UU w v req.
        rh_bose r TT /\ rh_bose r UU /\ rh_pricing r k pr /\
        rh_bose_l UU = rh_bose_l TT /\ FINITE (rh_bose_l TT) /\
        FINITE (rh_bose_x TT) /\ FINITE (rh_bose_x UU) /\
        w IN ring_carrier (rh_bose_weights k TT) /\
        v IN ring_carrier (rh_bose_weights k UU) /\
        (!e. e IN rh_bose_degrees UU ==> req e IN rh_bose_degrees TT) /\
        rh_view_le (rh_view_center (rh_bose_label UU))
                   (rh_view_center (rh_bose_label TT)) /\
        rh_view_le
          (rh_view_comap (rh_view_carrier (rh_bose_seat UU)) (rh_bose_seat TT)
             (\c. rh_bose_deg_code TT (req (rh_bose_deg_decode UU c))))
          (rh_bose_seat UU) /\
        (!l e. l IN rh_bose_l TT /\ e IN rh_bose_degrees UU
               ==> rh_bose_entry r k UU pr v l e =
                   rh_bose_entry r k TT pr w l (req e)) /\
        (!l e. l IN rh_bose_l TT /\ e IN rh_bose_degrees UU /\
               ~(rh_bose_entry r k TT pr w l (req e) = ring_0 k)
               ==> rh_bose_score UU t e <= rh_bose_score TT t (req e))
        ==> lib_ereal_le (rh_bose_press k UU pr t v) (rh_bose_press k TT pr t w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_BOSE_PRESS_LE_PULL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `req:(idx->num)#(idx->num)->(idx->num)#(idx->num)`;
    `\(l:idx) (e:(idx->num)#(idx->num)). ring_1 (r:A ring)`] THEN
  SUBGOAL_THEN `rh_pricing_map (pr:pricing) (ring_1 (r:A ring)) = ring_1 (k:B ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_pricing; ring_homomorphism];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_bose_entry; poly_mul; RING_SUM; RING_MUL_RID; RH_VIEW_PURE_CONST; RING_1]);;
