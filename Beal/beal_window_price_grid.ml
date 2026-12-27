(* ========================================================================= *)
(* The grid of a solo protocol: all dilated copies of the protocol by the    *)
(* products of powers (up to n) of the ratios of its bands, multiplexed into *)
(* one protocol with n + 1 slots per sensor; its price is the sum of the     *)
(* prices of the dilated copies, its fee the sum of the scale factors times  *)
(* the grid fee, and the grid fee tends to the fee of a matched test.        *)
(*                                                                           *)
(*   beal_wp_mux_window_protocol D n   the sheets of the grid                *)
(*   beal_wp_mux_fiber D n i           the sheets over D DELETE i            *)
(*   beal_wp_mux_line D i j f          the sheet with the slot j at the      *)
(*                                     sensor i and the slots of f elsewhere *)
(*   beal_wp_mux_grid_offset D n s     the offset of the sheet s             *)
(*   beal_wp_mux_ratio_prod D P s      the product of the powers of the      *)
(*                                     ratios, by the slots of the sheet s   *)
(*   beal_wp_mux_factor D P g s        the scale of the solo protocol on the *)
(*                                     sheet s                               *)
(*   beal_wp_mux_stretch P g           the dilated solo protocol             *)
(*   beal_wp_mux_grid D P g n          the grid                              *)
(*   beal_wp_mux_grid_fee k A D P n    the grid fee                          *)
(*   BEAL_WP_MUX_WINDOW_PROTOCOL_FINITE                                      *)
(*                                     the sets of sheets are finite         *)
(*   BEAL_WP_MUX_COORD, BEAL_WP_MUX_OTHER                                    *)
(*                                     the slots of beal_wp_mux_line D i j f *)
(*   BEAL_WP_MUX_LINE_EQUIV            beal_wp_mux_line D i is a bijection   *)
(*   BEAL_WP_MUX_LT_GRID_OFFSET, BEAL_WP_MUX_GRID_OFFSET_LINE                *)
(*                                     the offsets                           *)
(*   BEAL_WP_MUX_RATIO_PROD_POS, _FACTOR_POS                                 *)
(*                                     positivity                            *)
(*   BEAL_WP_MUX_FACTOR_LINE           the scale factors along a line        *)
(*   BEAL_WP_MUX_GRID_CLAUSES          the components of the grid            *)
(*   BEAL_WP_MUX_GRID                  the grid is a protocol                *)
(*   BEAL_WP_MUX_BAND_GRID             the bands of the grid                 *)
(*   BEAL_WP_MUX_COST_GRID             the price of the grid                 *)
(*   BEAL_WP_MUX_FEE_GRID              the fee of the grid                   *)
(*   BEAL_WP_MUX_MATCH_LIMIT_GRID_FEE  the limit of the grid fee             *)
(* Lemmas: BEAL_WP_MUX_GRID_SUM_IXSIGMA (a sum over ixsigma as a double      *)
(* sum), _SUM_LINE (the sum over the sheets as the double sum over the slots *)
(* at a sensor and the fibers), _LIMIT_GP (the truncated geometric sums tend *)
(* to inv(&1 - q)).                                                          *)
(*                                                                           *)
(* Encoding (finite index sets are finite sets of idx, Tensor/tr_basic.ml).  *)
(* - The sheets of the grid, the functions from the sensors to the slots     *)
(*   below n + 1, are the set beal_wp_mux_window_protocol D n =              *)
(*   ixpi D (\i. ixnums (n + 1)) of codes; a sheet is s:idx, its slot at the *)
(*   sensor i is the code ixapp D s i = Ixn m, and the number of the slot is *)
(*   @m. ixapp D s i = Ixn m (the decoding of                                *)
(*   Beal/beal_sensor_power_sensors.ml). beal_wp_mux_fiber D n i is the same *)
(*   over D DELETE i. The sensors of the grid are the pairs ixpair i f of    *)
(*   ixsigma D (beal_wp_mux_fiber D n); the components of such a pair F' are *)
(*   ixfst F', ixsnd F'.                                                     *)
(* - beal_wp_mux_line D i j f is the code of the sheet (curried in the slot  *)
(*   j:num and the fiber code f), and BEAL_WP_MUX_LINE_EQUIV says that it is *)
(*   a bijection from the pairs of a slot j < n + 1 and a member of the      *)
(*   fiber onto the sheets (typing, injectivity, surjectivity).              *)
(* - A factor is a positive real: beal_wp_mux_ratio_prod and                 *)
(*   beal_wp_mux_factor are reals with the positivity statements             *)
(*   BEAL_WP_MUX_RATIO_PROD_POS, _FACTOR_POS; g:real with &0 < g. The        *)
(*   product over the sensors is product D.                                  *)
(* - The solo protocol is P:beal_wp_mux with beal_wp_mux k A {ixunit} D 1 P  *)
(*   (Beal/beal_window_price_solo.ml); beal_wp_mux_stretch P g is            *)
(*   beal_wp_mux_scale P g (inv g); the grid is the literal tuple, a         *)
(*   protocol with the sheets beal_wp_mux_window_protocol D n, the sensors   *)
(*   ixsigma D (beal_wp_mux_fiber D n) and n + 1 slots (BEAL_WP_MUX_GRID).   *)
(* - In BEAL_WP_MUX_COST_GRID the argument de of the grid is                 *)
(*   \F'. de (ixfst F'); sums over the sheets are                            *)
(*   sum (beal_wp_mux_window_protocol D n); the sum over the slots in        *)
(*   beal_wp_mux_grid_fee is over {j:num | j < n + 1}; the limit is          *)
(*   (.. ---> l) sequentially.                                               *)
(* - The definitions take the carrier D of the sensors;                      *)
(*   beal_wp_mux_grid_fee takes k and A (for the rms of the windows).        *)
(* - BEAL_WP_MUX_COST_GRID and BEAL_WP_MUX_MATCH_LIMIT_GRID_FEE have the     *)
(*   typing of the environment (finite nonempty carrier),                    *)
(*   BEAL_WP_MUX_COST_GRID that of the scaled model;                         *)
(*   BEAL_WP_MUX_MATCH_LIMIT_GRID_FEE has the match at phantom types         *)
(*   (:B) (:I) (it uses BEAL_WP_MUX_MATCH_FEE only).                         *)
(* Inputs: Beal/beal_window_price_solo.ml (solo protocols,                   *)
(* beal_wp_mux_match, BEAL_WP_MUX_SOLO_COST, BEAL_WP_MUX_SOLO_READ,          *)
(* BEAL_WP_MUX_MATCH_FEE; through it Beal/beal_sensor_read.ml,               *)
(* Beal/beal_window_protocol_fee.ml: beal_wp_mux_fee,                        *)
(* Beal/beal_sensor_slots.ml: beal_sens_ratio, beal_sens_band_at),           *)
(* Beal/beal_window_price_factors.ml (the factors; none of its names is      *)
(* cited here), Tensor/tr_basic.ml.                                          *)
(* Proofs. BEAL_WP_MUX_BAND_GRID: unfold beal_wp_mux_band,                   *)
(* beal_sens_band_at at the scaled base; BEAL_SENS_RATIO_SCALE,              *)
(* BEAL_BAND_SCALE_SCALE, BEAL_WP_MUX_FACTOR_LINE.                           *)
(* BEAL_WP_MUX_COST_GRID: unfold beal_wp_mux_cost; BEAL_WP_MUX_SOLO_COST     *)
(* and, for each sheet s, the equality of the readings                       *)
(* (BEAL_WP_MUX_SOLO_READ, unfold beal_wp_mux_read): the slots of the grid   *)
(* on the sheet s are the (ixpair i f, j) with beal_wp_mux_line D i j f = s, *)
(* exactly one for each i (BEAL_WP_MUX_LINE_EQUIV), with the band of         *)
(* BEAL_WP_MUX_BAND_GRID; the finite sups by unfolding beal_pc_read_fsup.    *)
(* BEAL_WP_MUX_FEE_GRID: the sum over ixsigma as a double sum                *)
(* (BEAL_WP_MUX_GRID_SUM_IXSIGMA), the sum over the sheets reindexed by      *)
(* beal_wp_mux_line (BEAL_WP_MUX_GRID_SUM_LINE, from BEAL_WP_MUX_LINE_EQUIV  *)
(* and SUM_IMAGE), then BEAL_WP_MUX_FACTOR_LINE.                             *)
(* BEAL_WP_MUX_MATCH_LIMIT_GRID_FEE: BEAL_WP_MUX_MATCH_FEE, REALLIM_SUM over *)
(* D, the geometric series (BEAL_WP_MUX_GRID_LIMIT_GP: the sum of q^j for    *)
(* j < n + 1 tends to inv(&1 - q), 0 < q < 1: BEAL_SENS_RATIO_POS,           *)
(* _RATIO_LT) and the width (&1 - q) / lo of the band.                       *)
(* Arithmetic priority: real. Natural numbers: n, the slots j, j' and the    *)
(* decoded slots m, all annotated or forced by Ixn.                          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_solo.ml";;
needs "Beal/beal_window_price_factors.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sheets of the grid: the functions from the sensors to the slots.      *)
(* ------------------------------------------------------------------------- *)

(* The sheets: the functions from D to the slots below n + 1, as codes *)
let beal_wp_mux_window_protocol = new_definition
 `beal_wp_mux_window_protocol (D:idx->bool) (n:num) =
    ixpi D (\i. ixnums (n + 1))`;;

(* The fiber at i: the sheets over D DELETE i *)
let beal_wp_mux_fiber = new_definition
 `beal_wp_mux_fiber (D:idx->bool) (n:num) (i:idx) =
    beal_wp_mux_window_protocol (D DELETE i) n`;;

(* The sheet with the slot j at the sensor i and the slots of f elsewhere *)
let beal_wp_mux_line = new_definition
 `beal_wp_mux_line (D:idx->bool) (i:idx) (j:num) (f:idx) =
    ixfun D (\k. if k = i then Ixn j else ixapp (D DELETE i) f k)`;;

(* The sets of sheets are finite *)
let BEAL_WP_MUX_WINDOW_PROTOCOL_FINITE = prove
 (`!D (n:num). FINITE D ==> FINITE (beal_wp_mux_window_protocol D n)`,
  ASM_SMT_TAC[beal_wp_mux_window_protocol; TR_BASIC_FINITE_IXPI;
    TR_BASIC_FINITE_IXNUMS]);;

let BEAL_WP_MUX_COORD = prove
 (`!D i (j:num) f.
        FINITE D /\ i IN D
        ==> ixapp D (beal_wp_mux_line D i j f) i = Ixn j`,
  SIMP_TAC[beal_wp_mux_line; TR_BASIC_IXAPP_IXFUN]);;

let BEAL_WP_MUX_OTHER = prove
 (`!D i (j:num) f k.
        FINITE D /\ k IN D /\ ~(k = i)
        ==> ixapp D (beal_wp_mux_line D i j f) k = ixapp (D DELETE i) f k`,
  SIMP_TAC[beal_wp_mux_line; TR_BASIC_IXAPP_IXFUN]);;

(* beal_wp_mux_line D i is a bijection from the pairs of a slot and a        *)
(* member of the fiber at i onto the sheets: typing, injectivity,            *)
(* surjectivity                                                              *)
let BEAL_WP_MUX_LINE_EQUIV = prove
 (`!D (n:num) i.
        FINITE D /\ i IN D
        ==> (!(j:num) f.
                j < n + 1 /\ f IN beal_wp_mux_fiber D n i
                ==> beal_wp_mux_line D i j f IN
                    beal_wp_mux_window_protocol D n) /\
            (!(j:num) f (j':num) f'.
                j < n + 1 /\ f IN beal_wp_mux_fiber D n i /\
                j' < n + 1 /\ f' IN beal_wp_mux_fiber D n i /\
                beal_wp_mux_line D i j f = beal_wp_mux_line D i j' f'
                ==> j = j' /\ f = f') /\
            (!s. s IN beal_wp_mux_window_protocol D n
                 ==> ?(j:num) f.
                        j < n + 1 /\ f IN beal_wp_mux_fiber D n i /\
                        s = beal_wp_mux_line D i j f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (D DELETE (i:idx))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE]; ALL_TAC] THEN
  REWRITE_TAC[beal_wp_mux_fiber; beal_wp_mux_window_protocol] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_wp_mux_line;
      TR_BASIC_IXFUN_IN_IXPI] THEN ASM_SMT_TAC[TR_BASIC_IN_IXNUMS;
      TR_BASIC_IXAPP_IN_IXPI];
    ASM_SMT_TAC[BEAL_WP_MUX_COORD; TR_BASIC_IXPI_EXT; BEAL_WP_MUX_OTHER];
    X_GEN_TAC `s:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`D:idx->bool`; `\i:idx. ixnums (n + 1)`; `s:idx`; `i:idx`]
      TR_BASIC_IXAPP_IN_IXPI) THEN
    ASM_REWRITE_TAC[TR_BASIC_IN_IXNUMS] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`j:num`; `ixfun (D DELETE (i:idx)) (\k. ixapp D s k)`] THEN
    ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXFUN_IXAPP; beal_wp_mux_line;
      TR_BASIC_IXFUN_EQ]]);;

(* The offset of the sheet s *)
let beal_wp_mux_grid_offset = new_definition
 `beal_wp_mux_grid_offset (D:idx->bool) (n:num) (s:idx) =
    &(n + 1) + &1 +
    sum D (\i. &(n + 1) - &(@m. ixapp D s i = Ixn m))`;;

let BEAL_WP_MUX_LT_GRID_OFFSET = prove
 (`!D (n:num) s.
        FINITE D /\ s IN beal_wp_mux_window_protocol D n
        ==> &(n + 1) < beal_wp_mux_grid_offset D n s`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[beal_wp_mux_grid_offset; SUM_POS_LE;
    TR_BASIC_IXAPP_IN_IXPI; beal_wp_mux_window_protocol; TR_BASIC_IN_IXNUMS]);;

let BEAL_WP_MUX_GRID_OFFSET_LINE = prove
 (`!D (n:num) i (j:num) f.
        FINITE D /\ i IN D /\ j < n + 1 /\ f IN beal_wp_mux_fiber D n i
        ==> beal_wp_mux_grid_offset D n (beal_wp_mux_line D i j f) =
            beal_wp_mux_grid_offset D n (beal_wp_mux_line D i 0 f) - &j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_grid_offset] THEN
  SUBGOAL_THEN
   `!j:num. sum D (\k. &(n + 1) -
                       &(@m. ixapp D (beal_wp_mux_line D i j f) k = Ixn m)) =
            (&(n + 1) - &j) +
            sum (D DELETE i)
                (\k. &(n + 1) - &(@m. ixapp (D DELETE i) f k = Ixn m))`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `j':num` THEN
    SUBGOAL_THEN `D = (i:idx) INSERT (D DELETE i)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CLAUSES; FINITE_DELETE; IN_DELETE; BEAL_WP_MUX_COORD;
      TR_BASIC_IDX_INJ; MESON[] `(@m:num. j = m) = j`] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_DELETE; BEAL_WP_MUX_OTHER];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The scale factors of the sheets, and the grid.                            *)
(* ------------------------------------------------------------------------- *)

(* The product of the powers of the ratios, by the slots of the sheet s *)
let beal_wp_mux_ratio_prod = new_definition
 `beal_wp_mux_ratio_prod (D:idx->bool) (P:beal_wp_mux) (s:idx) =
    product D (\i. beal_sens_ratio (beal_wp_mux_base P i) pow
                   (@m. ixapp D s i = Ixn m))`;;

(* It is positive *)
let BEAL_WP_MUX_RATIO_PROD_POS = prove
 (`!D (P:beal_wp_mux) s. FINITE D ==> &0 < beal_wp_mux_ratio_prod D P s`,
  ASM_SMT_TAC[beal_wp_mux_ratio_prod; PRODUCT_POS_LT; REAL_POW_LT;
    BEAL_SENS_RATIO_POS]);;

(* The scale of the solo protocol on the sheet s *)
let beal_wp_mux_factor = new_definition
 `beal_wp_mux_factor (D:idx->bool) (P:beal_wp_mux) (g:real) (s:idx) =
    g * beal_wp_mux_ratio_prod D P s`;;

(* It is positive *)
let BEAL_WP_MUX_FACTOR_POS = prove
 (`!D (P:beal_wp_mux) g s.
        FINITE D /\ &0 < g ==> &0 < beal_wp_mux_factor D P g s`,
  ASM_SMT_TAC[beal_wp_mux_factor; REAL_LT_MUL; BEAL_WP_MUX_RATIO_PROD_POS]);;

let BEAL_WP_MUX_FACTOR_LINE = prove
 (`!D (n:num) (P:beal_wp_mux) g i (j:num) f.
        FINITE D /\ i IN D /\ j < n + 1 /\ f IN beal_wp_mux_fiber D n i
        ==> beal_wp_mux_factor D P g (beal_wp_mux_line D i j f) =
            beal_wp_mux_factor D P g (beal_wp_mux_line D i 0 f) *
            beal_sens_ratio (beal_wp_mux_base P i) pow j`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_factor; beal_wp_mux_ratio_prod] THEN
  SUBGOAL_THEN
   `!j:num. product D
              (\k. beal_sens_ratio (beal_wp_mux_base (P:beal_wp_mux) k) pow
                   (@m. ixapp D (beal_wp_mux_line D i j f) k = Ixn m)) =
            beal_sens_ratio (beal_wp_mux_base P i) pow j *
            product (D DELETE i)
              (\k. beal_sens_ratio (beal_wp_mux_base P k) pow
                   (@m. ixapp (D DELETE i) f k = Ixn m))`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `j':num` THEN
    SUBGOAL_THEN `D = (i:idx) INSERT (D DELETE i)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE; BEAL_WP_MUX_COORD;
      TR_BASIC_IDX_INJ; MESON[] `(@m:num. j = m) = j`] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PRODUCT_EQ THEN ASM_SIMP_TAC[IN_DELETE; BEAL_WP_MUX_OTHER];
    REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC]);;

(* The dilated solo protocol (also stretches bands inversely) *)
let beal_wp_mux_stretch = new_definition
 `beal_wp_mux_stretch (P:beal_wp_mux) (g:real) =
    beal_wp_mux_scale P g (inv g)`;;

(* The grid: the dilated copies multiplexed into one protocol. The sheets    *)
(* are the codes of beal_wp_mux_window_protocol D n, the sensors the pairs   *)
(* ixpair i f of ixsigma D (beal_wp_mux_fiber D n), with n + 1 slots.        *)
let beal_wp_mux_grid = new_definition
 `beal_wp_mux_grid (D:idx->bool) (P:beal_wp_mux) (g:real) (n:num) =
    (((\s. beal_wp_mux_grid_offset D n s),
      (\s. beal_wp_mux_tap
             (beal_wp_mux_stretch P (beal_wp_mux_factor D P g s)) ixunit),
      (\F'. beal_wp_mux_win P (ixfst F')),
      (\F'. beal_wp_mux_base
              (beal_wp_mux_stretch P
                 (beal_wp_mux_factor D P g
                    (beal_wp_mux_line D (ixfst F') 0 (ixsnd F'))))
              (ixfst F')),
      (\F'. beal_wp_mux_grid_offset D n
              (beal_wp_mux_line D (ixfst F') 0 (ixsnd F'))),
      (\F' (j:num). beal_wp_mux_line D (ixfst F') j (ixsnd F')),
      (\F' (j:num).
           beal_wp_mux_top
             (beal_wp_mux_stretch P
                (beal_wp_mux_factor D P g
                   (beal_wp_mux_line D (ixfst F') j (ixsnd F'))))
             (ixfst F') 0)):beal_wp_mux)`;;

(* The components of the grid *)
let BEAL_WP_MUX_GRID_CLAUSES = prove
 (`!D (P:beal_wp_mux) g (n:num).
        beal_wp_mux_off (beal_wp_mux_grid D P g n) =
        (\s. beal_wp_mux_grid_offset D n s) /\
        beal_wp_mux_tap (beal_wp_mux_grid D P g n) =
        (\s. beal_wp_mux_tap
               (beal_wp_mux_stretch P (beal_wp_mux_factor D P g s)) ixunit) /\
        beal_wp_mux_win (beal_wp_mux_grid D P g n) =
        (\F'. beal_wp_mux_win P (ixfst F')) /\
        beal_wp_mux_base (beal_wp_mux_grid D P g n) =
        (\F'. beal_wp_mux_base
                (beal_wp_mux_stretch P
                   (beal_wp_mux_factor D P g
                      (beal_wp_mux_line D (ixfst F') 0 (ixsnd F'))))
                (ixfst F')) /\
        beal_wp_mux_start (beal_wp_mux_grid D P g n) =
        (\F'. beal_wp_mux_grid_offset D n
                (beal_wp_mux_line D (ixfst F') 0 (ixsnd F'))) /\
        beal_wp_mux_page (beal_wp_mux_grid D P g n) =
        (\F' (j:num). beal_wp_mux_line D (ixfst F') j (ixsnd F')) /\
        beal_wp_mux_top (beal_wp_mux_grid D P g n) =
        (\F' (j:num).
             beal_wp_mux_top
               (beal_wp_mux_stretch P
                  (beal_wp_mux_factor D P g
                     (beal_wp_mux_line D (ixfst F') j (ixsnd F'))))
               (ixfst F') 0)`,
  REWRITE_TAC[beal_wp_mux_grid; BEAL_WP_MUX_TUPLE]);;

(* The grid is a protocol *)
let BEAL_WP_MUX_GRID = prove
 (`!(k:K ring) A D P g (n:num).
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\ &0 < g
        ==> beal_wp_mux k A (beal_wp_mux_window_protocol D n)
              (ixsigma D (beal_wp_mux_fiber D n)) (n + 1)
              (beal_wp_mux_grid D P g n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux; BEAL_WP_MUX_GRID_CLAUSES;
              TR_BASIC_IN_IXSIGMA] THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR; BEAL_WP_MUX_LT_GRID_OFFSET; beal_wp_mux_stretch;
    BEAL_WP_MUX_TAP_SCALE; BEAL_WP_TAP_LIST_SCALE; BEAL_WP_MUX_TAP;
      BEAL_WP_MUX_WIN; BEAL_WP_MUX_LINE_EQUIV; BEAL_WP_MUX_GRID_OFFSET_LINE]);;

let BEAL_WP_MUX_BAND_GRID = prove
 (`!(k:K ring) A D P g (n:num) F' (j:num).
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\ &0 < g /\
        F' IN ixsigma D (beal_wp_mux_fiber D n) /\ j < n + 1
        ==> beal_wp_mux_band (beal_wp_mux_grid D P g n) F' j =
            beal_wp_mux_base
              (beal_wp_mux_stretch P
                 (beal_wp_mux_factor D P g
                    (beal_wp_mux_line D (ixfst F') j (ixsnd F'))))
              (ixfst F')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXSIGMA] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:idx`
     (X_CHOOSE_THEN `f:idx` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR; beal_wp_mux_band; BEAL_WP_MUX_GRID_CLAUSES;
    beal_wp_mux_stretch; BEAL_WP_MUX_BASE_SCALE; beal_sens_band_at] THEN
  ASM_SMT_TAC[BEAL_WP_MUX_FACTOR_LINE; BEAL_WP_MUX_FACTOR_POS; REAL_POW_LT;
    BEAL_SENS_RATIO_POS; BEAL_SENS_RATIO_SCALE; REAL_LT_INV_EQ;
    BEAL_BAND_SCALE_SCALE; REAL_INV_MUL]);;

let BEAL_WP_MUX_COST_GRID = prove
 (`!(k:K ring) v kappa A D P g (Z:beal_sm) de (n:num).
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\ &0 < g
        ==> beal_wp_mux_cost k v kappa A (beal_wp_mux_window_protocol D n)
              (ixsigma D (beal_wp_mux_fiber D n)) (n + 1)
              (beal_wp_mux_grid D P g n) Z (\F'. de (ixfst F')) =
            sum (beal_wp_mux_window_protocol D n)
                (\s. beal_wp_mux_cost k v kappa A {ixunit} D 1
                       (beal_wp_mux_stretch P (beal_wp_mux_factor D P g s))
                       Z de)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [beal_wp_mux_cost] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `s:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[BEAL_WP_MUX_SOLO_COST] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ABBREV_TAC
   `P' = beal_wp_mux_stretch (P:beal_wp_mux) (beal_wp_mux_factor D P g s)` THEN
  SUBGOAL_THEN `beal_wp_mux (k:K ring) A {ixunit} D 1 P'` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_stretch; BEAL_WP_MUX_SCALE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_SOLO_READ; beal_wp_mux_read] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [BEAL_WP_MUX_GRID_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!i f (j:num).
        i IN D /\ f IN beal_wp_mux_fiber D n i /\ j < n + 1 /\
        beal_wp_mux_line D i j f = s
        ==> beal_wp_mux_slot (k:K ring) v kappa A (beal_wp_mux_grid D P g n)
              (Z:beal_sm) (\F'. de (ixfst F')) (ixpair i f) j =
            beal_wp_win_read Z A (beal_wp_mux_win P' i)
              (beal_wp_mux_base P' i) (beal_wp_mux_top P' i 0)
              (de i + beal_wp_win_slope k (beal_wp_mux_win P' i) v kappa)`
  (LABEL_TAC "slot") THENL
   [ASM_SMT_TAC[beal_wp_mux_slot; BEAL_WP_MUX_BAND_GRID;
     TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXPAIR; BEAL_WP_MUX_GRID_CLAUSES;
     beal_wp_mux_stretch; BEAL_WP_MUX_WIN_SCALE];
    ALL_TAC] THEN
  REWRITE_TAC[beal_pc_read_fsup; FUN_EQ_THM; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[BEAL_WP_MUX_GRID_CLAUSES] THEN
  EQ_TAC THEN DISCH_THEN(LABEL_TAC "all") THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL BEAL_WP_MUX_LINE_EQUIV) THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXSIGMA;
      TR_BASIC_IXPAIR];
    ASM_SMT_TAC[TR_BASIC_IN_IXSIGMA; TR_BASIC_IXPAIR]]);;

(* The grid fee: the fee per scaled sheet for the grid with n + 1 slots,     *)
(* after division by that sheet's scale factor                               *)
let beal_wp_mux_grid_fee = new_definition
 `beal_wp_mux_grid_fee (k:K ring) (A:beal_env) (D:idx->bool) (P:beal_wp_mux)
                       (n:num) =
    sum D (\i. (beal_wp_mux_weight P i *
                (beal_wp_psi (beal_sens_ratio (beal_wp_mux_base P i)) +
                 beal_wp_win_rms k A (beal_wp_mux_win P i))) /
               sum {j:num | j < n + 1}
                   (\j. beal_sens_ratio (beal_wp_mux_base P i) pow j))`;;

(* A sum over the coded sigma type as a double sum *)
let BEAL_WP_MUX_GRID_SUM_IXSIGMA = prove
 (`!J (B:idx->idx->bool) (h:idx->real).
        FINITE J /\ (!a. a IN J ==> FINITE (B a))
        ==> sum (ixsigma J B) h =
            sum J (\a. sum (B a) (\b. h (ixpair a b)))`,
  MATCH_ACCEPT_TAC BEAL_CONE_LIMIT_RSUM_IXSIGMA);;

(* The sum over the sheets as a sum over the slots at the sensor i and the   *)
(* fibers                                                                    *)
let BEAL_WP_MUX_GRID_SUM_LINE = prove
 (`!D (n:num) i (h:idx->real).
        FINITE D /\ i IN D
        ==> sum (beal_wp_mux_window_protocol D n) h =
            sum {j:num | j < n + 1}
                (\j. sum (beal_wp_mux_fiber D n i)
                         (\f. h (beal_wp_mux_line D i j f)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_LINE_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(fun inj ->
  SUBGOAL_THEN
   `beal_wp_mux_window_protocol D n =
    IMAGE (\(j,f). beal_wp_mux_line D i j f)
          {j,f | j IN {j:num | j < n + 1} /\ f IN beal_wp_mux_fiber D n i}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ; IN_ELIM_THM] THEN
    SMT_TAC[inj];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[SUM_SUM_PRODUCT; FINITE_NUMSEG_LT; beal_wp_mux_fiber;
    BEAL_WP_MUX_WINDOW_PROTOCOL_FINITE; FINITE_DELETE] THEN
  MATCH_MP_TAC SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; o_THM]));;

let BEAL_WP_MUX_FEE_GRID = prove
 (`!(k:K ring) A D P g (n:num).
        FINITE (beal_cone_env_carrier A) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\ &0 < g
        ==> beal_wp_mux_fee k A (ixsigma D (beal_wp_mux_fiber D n))
                            (beal_wp_mux_grid D P g n) =
            sum (beal_wp_mux_window_protocol D n)
                (\s. beal_wp_mux_factor D P g s) *
            beal_wp_mux_grid_fee k A D P n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i:idx. FINITE (beal_wp_mux_fiber D n i)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_fiber; BEAL_WP_MUX_WINDOW_PROTOCOL_FINITE;
     FINITE_DELETE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_wp_mux_fee; beal_wp_mux_grid_fee;
    BEAL_WP_MUX_GRID_SUM_IXSIGMA; GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`D:idx->bool`; `n:num`; `i:idx`;
                 `\s. beal_wp_mux_factor D (P:beal_wp_mux) g s`]
    BEAL_WP_MUX_GRID_SUM_LINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `q = beal_sens_ratio (beal_wp_mux_base (P:beal_wp_mux) i)` THEN
  ABBREV_TAC
   `W = beal_wp_mux_weight (P:beal_wp_mux) i *
        (beal_wp_psi q +
         beal_wp_win_rms (k:K ring) A (beal_wp_mux_win P i))` THEN
  ASM_SIMP_TAC[SUM_LMUL; SUM_RMUL; BEAL_WP_MUX_FACTOR_LINE] THEN
  SUBGOAL_THEN `&0 < sum {j:num | j < n + 1} (\j. q pow j)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_POS_LT_ALL THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    CONJ_TAC THENL [EXISTS_TAC `0` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_POW_LT; BEAL_SENS_RATIO_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_FIELD `&0 < G ==> (C * G) * W / G = C * W`;
    GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `f:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ABBREV_TAC
   `c0 = beal_wp_mux_factor D (P:beal_wp_mux) g (beal_wp_mux_line D i 0 f)` THEN
  SUBGOAL_THEN `&0 < c0` ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN ASM_SIMP_TAC[BEAL_WP_MUX_FACTOR_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_wp_mux_weight; BEAL_WP_MUX_GRID_CLAUSES; TR_BASIC_IXPAIR;
    beal_wp_mux_stretch; BEAL_WP_MUX_BASE_SCALE; BEAL_SENS_RATIO_SCALE;
    BEAL_BAND_LO_SCALE; REAL_LT_INV_EQ] THEN
  EXPAND_TAC "W" THEN REWRITE_TAC[beal_wp_mux_weight] THEN
  MP_TAC(SPEC `beal_wp_mux_base (P:beal_wp_mux) i` BEAL_BAND_POS) THEN
  UNDISCH_TAC `&0 < c0` THEN CONV_TAC REAL_FIELD);;

(* The truncated geometric sums tend to the inverse of 1 - q *)
let BEAL_WP_MUX_GRID_LIMIT_GP = prove
 (`!q. &0 < q /\ q < &1
       ==> ((\n:num. sum {j:num | j < n + 1} (\j. q pow j)) ---> inv(&1 - q))
           sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\n:num. sum {j:num | j < n + 1} (\j. q pow j)) =
    (\n. inv(&1 - q) * (&1 - q * q pow n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `{j:num | j < n + 1} = 0..n` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`q:real`; `n:num`] SUM_GP_BASIC) THEN
    REWRITE_TAC[real_pow] THEN
    ABBREV_TAC `s = sum (0..n) (\j. q pow j)` THEN
    UNDISCH_TAC `q < &1` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
   [REAL_ARITH `inv(&1 - q) = inv(&1 - q) * (&1 - q * &0)`] THEN
  MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_SUB THEN
  ASM_SMT_TAC[REALLIM_CONST; REALLIM_LMUL; REALLIM_POWN]);;

let BEAL_WP_MUX_MATCH_LIMIT_GRID_FEE = prove
 (`!(k:K ring) A D P t.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ beal_wp_mux k A {ixunit} D 1 P /\
        beal_wp_test k A t /\
        beal_wp_mux_match (:B) (:I) k A D P t
        ==> ((\n:num. beal_wp_mux_grid_fee k A D P n) --->
             beal_wp_test_fee k A t) sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP BEAL_WP_MUX_MATCH_FEE) THEN
  REWRITE_TAC[beal_wp_mux_grid_fee] THEN
  MATCH_MP_TAC REALLIM_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  ABBREV_TAC `B = beal_wp_mux_base (P:beal_wp_mux) i` THEN
  ABBREV_TAC `q = beal_sens_ratio B` THEN
  SUBGOAL_THEN `&0 < q /\ q < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[BEAL_SENS_RATIO_POS; BEAL_SENS_RATIO_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_wp_cmd_fee (k:K ring) A (Beal_wp_cmd_win (beal_wp_mux_win P i) B) =
    (beal_wp_mux_weight P i *
     (beal_wp_psi q + beal_wp_win_rms k A (beal_wp_mux_win P i))) /
    inv(&1 - q)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[beal_wp_cmd_fee; beal_wp_mux_weight; beal_band_width] THEN
    EXPAND_TAC "q" THEN
    REWRITE_TAC[beal_sens_ratio] THEN
    MP_TAC(SPEC `B:beal_band` BEAL_BAND_POS) THEN
    MP_TAC(SPEC `B:beal_band` BEAL_BAND_HI_POS) THEN
    MP_TAC(SPEC `B:beal_band` BEAL_BAND_LT) THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_DIV THEN ASM_SMT_TAC[REALLIM_CONST;
    BEAL_WP_MUX_GRID_LIMIT_GP; REAL_INV_EQ_0]);;

type_invention_error := false;;
