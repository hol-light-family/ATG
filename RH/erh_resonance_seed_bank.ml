(* ========================================================================= *)
(* The geometric payload of a high seed (items 1 to 4 of the definition of   *)
(* a seed in the ERH paper), for a general number field K. General version   *)
(* of RH/rh_resonance_seed_bank.ml (K = Q). Shared first factors, anchor     *)
(* and output packets (signals of algebraic integers) with their sectors,    *)
(* holding cells and lane permutations (the type erh_resonance_seed_bank),   *)
(* and the guarantee of a bank for an output signal at a wall height Z       *)
(* (erh_resonance_seed_bank_valid_at).                                       *)
(*                                                                           *)
(*   erh_resonance_seed_bank kh n Es S     the typing of a seed bank S       *)
(*   erh_resonance_seed_bank_big_m S, _big_x S, _big_w S, _key S, _ix S,     *)
(*   _iy S, _iw S, _ux S, _uy S, _x S, _y S, _w S, _perm S                   *)
(*                                     the components of S                   *)
(*   erh_resonance_seed_bank_valid_at kh n S q m C Z V out (:K) (:B)         *)
(*                                     the guarantee at the wall height Z    *)
(*   rh_resonance_seed_bank_raw_z m M, rh_resonance_seed_bank_split_z m M    *)
(*                                     the two wall heights (no K: constants *)
(*                                     of RH/rh_resonance_seed_bank.ml)      *)
(*   erh_resonance_seed_bank_raw, _valid  the guarantee at these two heights *)
(*   erh_resonance_seed_bank_pull S f   S pulled to other labels along f     *)
(*   ERH_RESONANCE_SEED_BANK_PULL       the typing of the pulled bank        *)
(*                                                                           *)
(* Encoding (RH/erh_primes_digit_defs.ml,                                    *)
(* RH/erh_comparison_core_test.ml).                                          *)
(* - The number field K is kh:A ring; its ring of integers O_K is            *)
(*   ring_of_integers kh, with the operations of kh (products, differences   *)
(*   and sums of integers are ring_mul kh, ring_sub kh, ring_sum kh).        *)
(* - The labels form a set Es of idx (the carrier of the views on them); a   *)
(*   signal on n lanes with values in O_K is num->idx->A used on the lanes   *)
(*   j < n and the labels of Es (RH/rh_resonance_sig.ml); a permutation of   *)
(*   the lanes is a function num->num that permutes the set of the j < n;    *)
(*   the controlled permutation of lanes is rh_resonance_scramble.           *)
(* - The data of a seed bank form the polymorphic record type                *)
(*   (A)erh_resonance_seed_bank (constructor erh_resonance_seed_bank_mk M X  *)
(*   W key Ix Iy Iw Ux Uy x y w perm), with the encodings of                 *)
(*   RH/rh_resonance_seed_bank.ml: the index sets X and W are finite sets    *)
(*   of idx; sectors are pairs real#real (RH/rh_resonance_seed_sector.ml),   *)
(*   cells carriers with rh_cell; the names _big_m, _big_x, _big_w avoid     *)
(*   collisions. The typing is the predicate                                 *)
(*   erh_resonance_seed_bank kh n Es S: that of                              *)
(*   RH/rh_resonance_seed_bank.ml (finite X and W, key maps W into X,        *)
(*   sectors and cells valid, perm i e a permutation of the lanes for e in   *)
(*   Es) and the values of x, y, w in O_K on the lanes and the labels of     *)
(*   Es.                                                                     *)
(* - erh_resonance_seed_bank_valid_at: the first conjunct is the typing      *)
(*   erh_resonance_seed_bank kh n (rh_view_carrier V) S (the labels are      *)
(*   those of V); then the conditions in the order of                        *)
(*   RH/rh_resonance_seed_bank.ml. The width bounds are                      *)
(*   erh_width_le (ring_of_integers kh); the sizes of X and W are CARD of    *)
(*   the sets; the logarithm of m is log(&m) (the two bounds on M force      *)
(*   m >= 2 whenever q >= 1); the equation for the output is equality of     *)
(*   the signals on the lanes and the labels of V, the sum over W being      *)
(*   ring_sum kh. The output signal is named out (o is a HOL constant);      *)
(*   that it has values in O_K follows from the equation.                    *)
(* - The last two conditions (agreement and localization) quantify over      *)
(*   all fields k and spectral algebras over k: as in                        *)
(*   RH/rh_resonance_seed_bank.ml the data are (k, A, alg, spec) with        *)
(*   rh_spectral_algebra k m A alg spec, k on the type K and A on the type   *)
(*   B given by the phantom arguments (kty:K->bool) (bty:B->bool) of         *)
(*   erh_resonance_seed_bank_valid_at, _raw and _valid (a user of the        *)
(*   predicate chooses the types, a proof of it is polymorphic); the core    *)
(*   tests are (red, ph) with                                                *)
(*   erh_core_test kh k A alg (rh_view_carrier V) red ph, evaluated by       *)
(*   erh_core_test_eval red ph and available for V by                        *)
(*   rh_core_test_available k spec m ph V.                                   *)
(* - erh_resonance_seed_bank_pull S f is a seed bank on the labels that f    *)
(*   maps into Es: ERH_RESONANCE_SEED_BANK_PULL.                             *)
(* - The definitions do not need number_field kh; the theorem has it as a    *)
(*   hypothesis.                                                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_sig.ml";;
needs "RH/rh_resonance_seed_endpoint.ml";;
needs "RH/erh_comparison_core_test.ml";;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/erh_primes_digit_defs.ml";;
needs "RH/rh_resonance_seed_bank.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The data of a seed bank and its typing.                                   *)
(* ------------------------------------------------------------------------- *)

let erh_resonance_seed_bank_INDUCT,erh_resonance_seed_bank_RECURSION =
  define_type
 "erh_resonance_seed_bank =
    erh_resonance_seed_bank_mk real (idx->bool) (idx->bool) (idx->idx)
      (idx->real#real) (idx->real#real) (idx->real#real)
      (idx->real^2->bool) (idx->real^2->bool)
      (idx->num->idx->A) (idx->num->idx->A) (idx->num->idx->A)
      (idx->idx->num->num)";;

let erh_resonance_seed_bank_big_m = define
 `erh_resonance_seed_bank_big_m
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = bm`;;

let erh_resonance_seed_bank_big_x = define
 `erh_resonance_seed_bank_big_x
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = bx`;;

let erh_resonance_seed_bank_big_w = define
 `erh_resonance_seed_bank_big_w
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = bw`;;

let erh_resonance_seed_bank_key = define
 `erh_resonance_seed_bank_key
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = key`;;

let erh_resonance_seed_bank_ix = define
 `erh_resonance_seed_bank_ix
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = ix`;;

let erh_resonance_seed_bank_iy = define
 `erh_resonance_seed_bank_iy
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = iy`;;

let erh_resonance_seed_bank_iw = define
 `erh_resonance_seed_bank_iw
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = iw`;;

let erh_resonance_seed_bank_ux = define
 `erh_resonance_seed_bank_ux
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = ux`;;

let erh_resonance_seed_bank_uy = define
 `erh_resonance_seed_bank_uy
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = uy`;;

let erh_resonance_seed_bank_x = define
 `erh_resonance_seed_bank_x
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = x`;;

let erh_resonance_seed_bank_y = define
 `erh_resonance_seed_bank_y
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = y`;;

let erh_resonance_seed_bank_w = define
 `erh_resonance_seed_bank_w
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = w`;;

let erh_resonance_seed_bank_perm = define
 `erh_resonance_seed_bank_perm
    (erh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy
       (x:idx->num->idx->A) y w perm_r) = perm_r`;;

let erh_resonance_seed_bank = new_definition
 `erh_resonance_seed_bank (kh:A ring) (n:num) (Es:idx->bool)
                          (S:(A)erh_resonance_seed_bank) <=>
    FINITE (erh_resonance_seed_bank_big_x S) /\
    FINITE (erh_resonance_seed_bank_big_w S) /\
    (!i. i IN erh_resonance_seed_bank_big_w S
         ==> erh_resonance_seed_bank_key S i IN erh_resonance_seed_bank_big_x S)
    /\
    (!i. i IN erh_resonance_seed_bank_big_x S
         ==> rh_clock_sector (erh_resonance_seed_bank_ix S i)) /\
    (!i. i IN erh_resonance_seed_bank_big_w S
         ==> rh_clock_sector (erh_resonance_seed_bank_iy S i) /\
             rh_clock_sector (erh_resonance_seed_bank_iw S i)) /\
    (!i. i IN erh_resonance_seed_bank_big_x S
         ==> rh_cell (erh_resonance_seed_bank_ux S i)) /\
    (!i. i IN erh_resonance_seed_bank_big_w S
         ==> rh_cell (erh_resonance_seed_bank_uy S i)) /\
    (!i e. i IN erh_resonance_seed_bank_big_w S /\ e IN Es
           ==> (erh_resonance_seed_bank_perm S i e) permutes {j | j < n}) /\
    (!i j e. i IN erh_resonance_seed_bank_big_x S /\ j < n /\ e IN Es
             ==> erh_resonance_seed_bank_x S i j e IN
                 ring_carrier(ring_of_integers kh)) /\
    (!i j e. i IN erh_resonance_seed_bank_big_w S /\ j < n /\ e IN Es
             ==> erh_resonance_seed_bank_y S i j e IN
                 ring_carrier(ring_of_integers kh) /\
                 erh_resonance_seed_bank_w S i j e IN
                 ring_carrier(ring_of_integers kh))`;;

(* ------------------------------------------------------------------------- *)
(* The guarantee of a bank.                                                  *)
(* ------------------------------------------------------------------------- *)

let erh_resonance_seed_bank_valid_at = new_definition
 `erh_resonance_seed_bank_valid_at (kh:A ring) (n:num)
     (S:(A)erh_resonance_seed_bank) (q:num) (m:num) (C:num) (Z:real)
     (V:(real^2)view) (out:num->idx->A) (kty:K->bool) (bty:B->bool) <=>
    erh_resonance_seed_bank kh n (rh_view_carrier V) S /\
    &1000 * &q <= erh_resonance_seed_bank_big_m S /\
    erh_resonance_seed_bank_big_m S <= &m pow C /\
    CARD (erh_resonance_seed_bank_big_x S) <= m EXP C /\
    CARD (erh_resonance_seed_bank_big_w S) <= m EXP C /\
    (!i. i IN erh_resonance_seed_bank_big_w S
         ==> rh_clock_triple (&q) (erh_resonance_seed_bank_big_m S)
               (erh_resonance_seed_bank_ix S (erh_resonance_seed_bank_key S i))
               (erh_resonance_seed_bank_iy S i)
               (erh_resonance_seed_bank_iw S i)) /\
    (!i. i IN erh_resonance_seed_bank_big_x S
         ==> rh_clock_sector_m_bound (erh_resonance_seed_bank_ix S i)
                                     (erh_resonance_seed_bank_big_m S)) /\
    (!P:real^2.
        CARD {i | i IN erh_resonance_seed_bank_big_x S /\
                  rh_clock_sector_interior (erh_resonance_seed_bank_ix S i) P}
        <= 2) /\
    (!i j e. i IN erh_resonance_seed_bank_big_x S /\ j < n /\
             e IN rh_view_carrier V
             ==> erh_width_le (ring_of_integers kh)
                   (erh_resonance_seed_bank_x S i j e) (log(&m) pow C)) /\
    (!i j e. i IN erh_resonance_seed_bank_big_w S /\ j < n /\
             e IN rh_view_carrier V
             ==> erh_width_le (ring_of_integers kh)
                   (erh_resonance_seed_bank_y S i j e) (log(&m) pow C)) /\
    (!i j. i IN erh_resonance_seed_bank_big_x S /\ j < n
           ==> rh_view_holds_on (rh_view_center V)
                 (erh_resonance_seed_bank_ux S i)
                 (erh_resonance_seed_bank_x S i j)) /\
    (!i j. i IN erh_resonance_seed_bank_big_w S /\ j < n
           ==> rh_view_holds_on (rh_view_center V)
                 (erh_resonance_seed_bank_uy S i)
                 (erh_resonance_seed_bank_y S i j)) /\
    (!i P. i IN erh_resonance_seed_bank_big_x S /\
           ~rh_clock_sector_interior (erh_resonance_seed_bank_ix S i) P
           ==> Z * norm P <=
               rh_pl_fun (rh_cell_support (erh_resonance_seed_bank_ux S i)) P)
    /\
    (!i P. i IN erh_resonance_seed_bank_big_w S /\
           ~rh_clock_sector_interior (erh_resonance_seed_bank_iy S i) P
           ==> erh_resonance_seed_bank_big_m S pow 10 * norm P <=
               rh_pl_fun (rh_cell_support (erh_resonance_seed_bank_uy S i)) P)
    /\
    (!i. i IN erh_resonance_seed_bank_big_w S
         ==> rh_view_holds (rh_view_center V) (&1000 % rh_axis)
                           (erh_resonance_seed_bank_perm S i)) /\
    (!i. i IN erh_resonance_seed_bank_big_w S
         ==> rh_view_holds (rh_view_center V) (--(&1000) % rh_axis)
                           (erh_resonance_seed_bank_perm S i)) /\
    (!j e. j < n /\ e IN rh_view_carrier V
           ==> out j e =
               ring_sum kh (erh_resonance_seed_bank_big_w S)
                 (\i. rh_resonance_scramble (erh_resonance_seed_bank_perm S i)
                                            (erh_resonance_seed_bank_w S i) j e))
    /\
    (!(k:K ring) (A:B ring) alg spec red ph.
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V
        ==> !i j P. i IN erh_resonance_seed_bank_big_w S /\ j < n /\
                    rh_clock_sector_endpoint (erh_resonance_seed_bank_iw S i) P
                    ==> rh_spectral_algebra_pass spec m
                          (erh_core_test_eval red ph
                             (\e. ring_sub kh (erh_resonance_seed_bank_w S i j e)
                                    (ring_mul kh
                                       (erh_resonance_seed_bank_x S
                                          (erh_resonance_seed_bank_key S i) j e)
                                       (erh_resonance_seed_bank_y S i j e))))
                          P) /\
    (!(k:K ring) (A:B ring) alg spec red ph.
        rh_spectral_algebra k m A alg spec /\
        erh_core_test kh k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V
        ==> !i j P. i IN erh_resonance_seed_bank_big_w S /\ j < n /\
                    rh_momentum_clock_horiz P /\
                    ~rh_clock_sector_endpoint (erh_resonance_seed_bank_iw S i) P
                    ==> rh_spectral_algebra_pass spec m
                          (erh_core_test_eval red ph
                             (erh_resonance_seed_bank_w S i j)) P)`;;

let erh_resonance_seed_bank_raw = new_definition
 `erh_resonance_seed_bank_raw (kh:A ring) (n:num)
     (S:(A)erh_resonance_seed_bank) (q:num) (m:num) (C:num) (V:(real^2)view)
     (out:num->idx->A) (kty:K->bool) (bty:B->bool) <=>
    erh_resonance_seed_bank_valid_at kh n S q m C
      (rh_resonance_seed_bank_raw_z m (erh_resonance_seed_bank_big_m S))
      V out kty bty`;;

let erh_resonance_seed_bank_valid = new_definition
 `erh_resonance_seed_bank_valid (kh:A ring) (n:num)
     (S:(A)erh_resonance_seed_bank) (q:num) (m:num) (C:num) (V:(real^2)view)
     (out:num->idx->A) (kty:K->bool) (bty:B->bool) <=>
    erh_resonance_seed_bank_valid_at kh n S q m C
      (rh_resonance_seed_bank_split_z m (erh_resonance_seed_bank_big_m S))
      V out kty bty`;;

(* ------------------------------------------------------------------------- *)
(* Pulling signals to different labels.                                      *)
(* ------------------------------------------------------------------------- *)

let erh_resonance_seed_bank_pull = new_definition
 `erh_resonance_seed_bank_pull (S:(A)erh_resonance_seed_bank) (f:idx->idx) =
    erh_resonance_seed_bank_mk (erh_resonance_seed_bank_big_m S)
      (erh_resonance_seed_bank_big_x S) (erh_resonance_seed_bank_big_w S)
      (erh_resonance_seed_bank_key S) (erh_resonance_seed_bank_ix S)
      (erh_resonance_seed_bank_iy S) (erh_resonance_seed_bank_iw S)
      (erh_resonance_seed_bank_ux S) (erh_resonance_seed_bank_uy S)
      (\i j e. erh_resonance_seed_bank_x S i j (f e))
      (\i j e. erh_resonance_seed_bank_y S i j (f e))
      (\i j e. erh_resonance_seed_bank_w S i j (f e))
      (\i e. erh_resonance_seed_bank_perm S i (f e))`;;

let ERH_RESONANCE_SEED_BANK_PULL = prove
 (`!(kh:A ring) n Es Es' (S:(A)erh_resonance_seed_bank) (f:idx->idx).
        number_field kh /\
        erh_resonance_seed_bank kh n Es S /\ (!e. e IN Es' ==> f e IN Es)
        ==> erh_resonance_seed_bank kh n Es' (erh_resonance_seed_bank_pull S f)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[erh_resonance_seed_bank; erh_resonance_seed_bank_pull;
              erh_resonance_seed_bank_big_x;
              erh_resonance_seed_bank_big_w; erh_resonance_seed_bank_key;
              erh_resonance_seed_bank_ix; erh_resonance_seed_bank_iy;
              erh_resonance_seed_bank_iw; erh_resonance_seed_bank_ux;
              erh_resonance_seed_bank_uy; erh_resonance_seed_bank_x;
              erh_resonance_seed_bank_y; erh_resonance_seed_bank_w;
              erh_resonance_seed_bank_perm] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;
