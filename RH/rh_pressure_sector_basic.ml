(* ========================================================================= *)
(* Sector entries, change of scalars, separation of the degree and sector    *)
(* views, and the pressure as a supremum of rates.                           *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_defs.ml).                                 *)
(*  - Change of scalars (RH_GRADED_SECTOR_MAP): the map of the scalars is    *)
(*    a function h mapping the carrier of k into that of k', with h 1 = 1    *)
(*    and multiplicative on the carrier (as in RH_VIEW_PURE_HOM); b has      *)
(*    the same rows and taps as a (rh_graded_x, rh_graded_i). The            *)
(*    coefficients of a are in the carrier of k.                             *)
(*  - The order of the extended reals is lib_ereal_le and lib_ereal_lt,      *)
(*    the extended real of a real is lib_ereal.                              *)
(*  - RH_GRADED_PRESSURE_LE, RH_GRADED_LT_PRESSURE_IFF and                   *)
(*    RH_GRADED_RATE_LE_PRESSURE are facts about sups and need no            *)
(*    hypothesis on a or P.                                                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 22 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GRADED_SECTOR_APPLY = prove
 (`!(k:A ring) a n d z.
        rh_graded_sector k a n d z =
        ring_product k {i | i < n}
          (\i. rh_graded_coeff a (ixapp {j | j < n} (ixfst z) i)
                 (rh_graded_decode a (ixapp {j | j < n} (ixsnd z) i)))`,
  REWRITE_TAC[rh_graded_sector]);;

let RH_GRADED_MONOID_HOM_PRODUCT = prove
 (`!(k:A ring) (k':B ring) (h:A->B) (s:C->bool) f.
        (!x. x IN ring_carrier k ==> h x IN ring_carrier k') /\
        h (ring_1 k) = ring_1 k' /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> h (ring_mul k x y) = ring_mul k' (h x) (h y)) /\
        FINITE s /\ (!i. i IN s ==> f i IN ring_carrier k)
        ==> h (ring_product k s f) = ring_product k' s (\i. h (f i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!i. i IN s ==> (f:C->A) i IN ring_carrier k` THEN
  UNDISCH_TAC `FINITE (s:C->bool)` THEN
  SPEC_TAC(`s:C->bool`,`s:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FORALL_IN_INSERT; RING_PRODUCT]);;

let RH_GRADED_SECTOR_INDEX = prove
 (`!(a:(A)rh_graded) n d z i.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        d IN rh_graded_degrees a /\
        z IN rh_view_carrier (rh_graded_sector_view a n d) /\ i < n
        ==> ixapp {j | j < n} (ixfst z) i IN rh_graded_l a`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `z IN rh_view_carrier (rh_graded_sector_view (a:(A)rh_graded) n d)` THEN
  ASM_SIMP_TAC[RH_GRADED_SECTOR_VIEW_CARRIER; rh_graded_indices] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_BASIC_IXPROD_FST_SND) THEN
  REWRITE_TAC[ixpow] THEN ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI; FINITE_NUMSEG_LT]);;

let RH_GRADED_DECODE_IN = prove
 (`!(a:(A)rh_graded) c. rh_graded_decode a c IN rh_graded_degrees a`,
  ASM_SIMP_TAC[rh_graded_decode; rh_graded_degrees; rh_graded_deg_decode;
    rh_graded_degs; IN_ELIM_THM]);;

let RH_GRADED_SECTOR_MAP = prove
 (`!(k:A ring) (k':B ring) a b h n d z.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a) /\
        (!l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a
               ==> rh_graded_coeff a l d IN ring_carrier k) /\
        rh_graded_x b = rh_graded_x a /\ rh_graded_i b = rh_graded_i a /\
        (!x. x IN ring_carrier k ==> h x IN ring_carrier k') /\
        h (ring_1 k) = ring_1 k' /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> h (ring_mul k x y) = ring_mul k' (h x) (h y)) /\
        (!l d. l IN rh_graded_l a /\ d IN rh_graded_degrees a
               ==> rh_graded_coeff b l d = h (rh_graded_coeff a l d)) /\
        d IN rh_graded_degrees a /\
        z IN rh_view_carrier (rh_graded_sector_view a n d)
        ==> rh_graded_sector k' b n d z = h (rh_graded_sector k a n d z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_graded_sector] THEN
  SUBGOAL_THEN `rh_graded_decode (b:(B)rh_graded) = rh_graded_decode (a:(A)rh_graded)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; rh_graded_decode];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `{i:num | i < n}`;
                 `\i:num. rh_graded_coeff (a:(A)rh_graded)
                        (ixapp {j:num | j < n} (ixfst z) i)
                        (rh_graded_decode a (ixapp {j:num | j < n} (ixsnd z) i))`]
        RH_GRADED_MONOID_HOM_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[RH_GRADED_SECTOR_INDEX; RH_GRADED_DECODE_IN];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RING_PRODUCT_EQ; RH_GRADED_SECTOR_INDEX;
    RH_GRADED_DECODE_IN]);;

let RH_GRADED_IXPROD_EQ = prove
 (`!X Y X' Y' a b.
        a IN ixprod X Y /\ b IN ixprod X' Y' /\
        ixfst a = ixfst b /\ ixsnd a = ixsnd b
        ==> a = b`,
  MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

let RH_GRADED_SEPARATES_ATOM = prove
 (`!(s:S) D. rh_view_separates (rh_view_atom s D)`,
  REWRITE_TAC[rh_view_separates; RH_VIEW_REL_ATOM] THEN MESON_TAC[]);;

let RH_GRADED_SEPARATES_CENTER = prove
 (`!V:(real^N)view. rh_view_separates (rh_view_center V)`,
  REWRITE_TAC[rh_view_separates; RH_VIEW_REL_CENTER] THEN MESON_TAC[]);;

let RH_GRADED_SEPARATES_COMAP = prove
 (`!(V:(S)view) Y r.
        rh_view_separates V /\ (!x y. x IN Y /\ y IN Y /\ r x = r y ==> x = y)
        ==> rh_view_separates (rh_view_comap Y V r)`,
  REWRITE_TAC[rh_view_separates; RH_VIEW_REL_COMAP] THEN MESON_TAC[]);;

let RH_GRADED_SEPARATES_PROD = prove
 (`!V W:(S)view.
        rh_view_separates V /\ rh_view_separates W
        ==> rh_view_separates (rh_view_prod V W)`,
  REWRITE_TAC[rh_view_separates; RH_VIEW_REL_PROD] THEN
  MESON_TAC[RH_GRADED_IXPROD_EQ]);;

let RH_GRADED_SEPARATES_PI = prove
 (`!(J:B->bool) (V:B->(S)view).
        FINITE J /\ (!j. j IN J ==> rh_view_separates (V j))
        ==> rh_view_separates (rh_view_pi J V)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_view_separates; RH_VIEW_REL_PI] THEN
  ASM_SMT_TAC[rh_view_separates; TR_BASIC_IXPI_EXT]);;

let RH_GRADED_SEPARATES_POW = prove
 (`!(V:(S)view) n.
        rh_view_separates V ==> rh_view_separates (rh_view_pow V n)`,
  ASM_SMT_TAC[rh_view_pow; RH_GRADED_SEPARATES_PI; FINITE_NUMSEG_LT]);;

let RH_GRADED_DEGREE_VIEW_SEPARATES = prove
 (`!a:(A)rh_graded.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a)
        ==> rh_view_separates (rh_graded_degree_view a)`,
  ASM_SMT_TAC[rh_graded_degree_view; rh_graded_place; RH_GRADED_SEPARATES_PROD;
    RH_GRADED_SEPARATES_PI; RH_GRADED_SEPARATES_ATOM]);;

let RH_GRADED_SECTOR_VIEW_SEPARATES = prove
 (`!(a:(A)rh_graded) n d.
        FINITE (rh_graded_x a) /\ FINITE (rh_graded_i a)
        ==> rh_view_separates (rh_graded_sector_view a n d)`,
  ASM_SMT_TAC[rh_graded_sector_view; RH_GRADED_SEPARATES_PROD;
    RH_GRADED_SEPARATES_POW; RH_GRADED_SEPARATES_CENTER; RH_GRADED_SEPARATES_COMAP;
    RH_GRADED_DEGREE_VIEW_SEPARATES]);;

let RH_GRADED_PRESSURE_LE = prove
 (`!(k:A ring) a P e.
        (!n d. 0 < n /\ d IN rh_graded_degrees a /\
               rh_graded_sector_nonzero k a n d
               ==> lib_ereal_le (lib_ereal (rh_graded_rate k a P n d)) e)
        ==> lib_ereal_le (rh_graded_pressure k a P) e`,
  ASM_SMT_TAC[rh_graded_pressure; LIB_EREAL_SUP]);;

let RH_GRADED_LT_PRESSURE_IFF = prove
 (`!(k:A ring) a P e.
        lib_ereal_lt e (rh_graded_pressure k a P) <=>
        ?n. 0 < n /\
            ?d. d IN rh_graded_degrees a /\ rh_graded_sector_nonzero k a n d /\
                lib_ereal_lt e (lib_ereal (rh_graded_rate k a P n d))`,
  ASM_SMT_TAC[rh_graded_pressure; LIB_EREAL_SUP; LIB_EREAL_NOT_LT;
    LIB_EREAL_LE_TRANS]);;

let RH_GRADED_RATE_LE_PRESSURE = prove
 (`!(k:A ring) a P n d.
        0 < n /\ d IN rh_graded_degrees a /\ rh_graded_sector_nonzero k a n d
        ==> lib_ereal_le (lib_ereal (rh_graded_rate k a P n d))
                         (rh_graded_pressure k a P)`,
  ASM_SMT_TAC[rh_graded_pressure; LIB_EREAL_SUP]);;
