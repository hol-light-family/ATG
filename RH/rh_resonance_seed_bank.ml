(* ========================================================================= *)
(* The geometric payload of a high seed (items 1 to 4 of the definition of   *)
(* a seed in the ERH paper): shared first factors, anchor and output packets *)
(* with their sectors, holding cells and lane permutations (the type         *)
(* rh_resonance_seed_bank), and the guarantee of a bank for an output        *)
(* signal at a wall height Z (rh_resonance_seed_bank_valid_at), with the     *)
(* two wall heights rh_resonance_seed_bank_raw_z and                         *)
(* rh_resonance_seed_bank_split_z.                                           *)
(*                                                                           *)
(*   rh_resonance_seed_bank n Es S     the typing of a seed bank S           *)
(*   rh_resonance_seed_bank_big_m S, _big_x S, _big_w S, _key S, _ix S,      *)
(*   _iy S, _iw S, _ux S, _uy S, _x S, _y S, _w S, _perm S                   *)
(*                                     the components of S                   *)
(*   rh_resonance_seed_bank_valid_at n S q m C Z V out (:K) (:B)             *)
(*                                     the guarantee at the wall height Z    *)
(*   rh_resonance_seed_bank_raw_z m M, _split_z m M  the two wall heights    *)
(*   rh_resonance_seed_bank_raw, _valid  the guarantee at these two heights  *)
(*   rh_resonance_seed_bank_pull S f   S pulled to other labels along f      *)
(*   RH_RESONANCE_SEED_BANK_PULL       the typing of the pulled bank         *)
(*                                                                           *)
(* Encoding (K = Q, so O_K is the integers).                                 *)
(* - The labels form a set Es of idx (the carrier of the views on them); a   *)
(*   signal on n lanes with values in O_K is num->idx->int used on the       *)
(*   lanes j < n and the labels of Es (RH/rh_resonance_sig.ml); a            *)
(*   permutation of the lanes is a function num->num that permutes the set   *)
(*   of the j < n (so it is the identity off the lanes); the controlled      *)
(*   permutation of lanes is rh_resonance_scramble.                          *)
(* - The data of a seed bank form the record type rh_resonance_seed_bank     *)
(*   (constructor rh_resonance_seed_bank_mk M X W key Ix Iy Iw Ux Uy x y w   *)
(*   perm). The index sets X and W are finite sets of idx (the codes of the  *)
(*   universal index type of Tensor/tr_basic.ml, e.g. ixpair, ixnums);       *)
(*   functions on X and W are functions on idx used there. The systematic    *)
(*   names of M, X, W collide with those of x and w, hence _big_m (as for    *)
(*   the clock parameters), _big_x, _big_w. Sectors are pairs real#real      *)
(*   (RH/rh_resonance_seed_sector.ml), cells carriers with rh_cell. The      *)
(*   typing (finite X and W, key maps W into X, sectors and cells valid,     *)
(*   perm i e a permutation of the lanes for e in Es) is the predicate       *)
(*   rh_resonance_seed_bank n Es S.                                          *)
(* - rh_resonance_seed_bank_valid_at: the first conjunct is the typing       *)
(*   rh_resonance_seed_bank n (rh_view_carrier V) S (the labels are those    *)
(*   of V); then the conditions of the guarantee. The sizes of X and W are   *)
(*   CARD of the sets; the logarithm of m is log(&m) (the two bounds on M    *)
(*   force m >= 2 whenever q >= 1, as for digit primes); the equation for    *)
(*   the output is equality of the signals on the lanes and the labels of V  *)
(*   (isum over W). The output signal is named out (o is a HOL constant).    *)
(* - The last two conditions (agreement and localization) quantify over      *)
(*   all fields k and spectral algebras A over k: as in                      *)
(*   RH/rh_activation_transfer_defs.ml the data are (k, A, alg, spec) with   *)
(*   rh_spectral_algebra k m A alg spec (it includes field k), and the core  *)
(*   tests are (red, ph) with rh_core_test k A alg (rh_view_carrier V) red   *)
(*   ph (RH/rh_comparison_core_test.ml). The quantification is over k on a   *)
(*   type K and A on a type B given by the phantom arguments (:K) (:B) of    *)
(*   rh_resonance_seed_bank_valid_at, _raw and _valid (used as in            *)
(*   dimindex(:N); a user of the predicate chooses the types, a proof of it  *)
(*   is polymorphic).                                                        *)
(* - rh_resonance_seed_bank_pull S f is a seed bank on the labels that f     *)
(*   maps into Es: RH_RESONANCE_SEED_BANK_PULL.                              *)
(* - rh_resonance_seed_bank_raw_z ignores its first argument.                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_sig.ml";;
needs "RH/rh_resonance_seed_endpoint.ml";;
needs "RH/rh_comparison_core_test.ml";;
needs "RH/rh_price_geometry_cell.ml";;
needs "RH/rh_primes_digit_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The data of a seed bank and its typing.                                   *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_seed_bank_INDUCT,rh_resonance_seed_bank_RECURSION = define_type
 "rh_resonance_seed_bank =
    rh_resonance_seed_bank_mk real (idx->bool) (idx->bool) (idx->idx)
      (idx->real#real) (idx->real#real) (idx->real#real)
      (idx->real^2->bool) (idx->real^2->bool)
      (idx->num->idx->int) (idx->num->idx->int) (idx->num->idx->int)
      (idx->idx->num->num)";;

let rh_resonance_seed_bank_big_m = define
 `rh_resonance_seed_bank_big_m
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = bm`;;

let rh_resonance_seed_bank_big_x = define
 `rh_resonance_seed_bank_big_x
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = bx`;;

let rh_resonance_seed_bank_big_w = define
 `rh_resonance_seed_bank_big_w
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = bw`;;

let rh_resonance_seed_bank_key = define
 `rh_resonance_seed_bank_key
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = key`;;

let rh_resonance_seed_bank_ix = define
 `rh_resonance_seed_bank_ix
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = ix`;;

let rh_resonance_seed_bank_iy = define
 `rh_resonance_seed_bank_iy
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = iy`;;

let rh_resonance_seed_bank_iw = define
 `rh_resonance_seed_bank_iw
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = iw`;;

let rh_resonance_seed_bank_ux = define
 `rh_resonance_seed_bank_ux
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = ux`;;

let rh_resonance_seed_bank_uy = define
 `rh_resonance_seed_bank_uy
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = uy`;;

let rh_resonance_seed_bank_x = define
 `rh_resonance_seed_bank_x
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = x`;;

let rh_resonance_seed_bank_y = define
 `rh_resonance_seed_bank_y
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = y`;;

let rh_resonance_seed_bank_w = define
 `rh_resonance_seed_bank_w
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = w`;;

let rh_resonance_seed_bank_perm = define
 `rh_resonance_seed_bank_perm
    (rh_resonance_seed_bank_mk bm bx bw key ix iy iw ux uy x y w perm_r) = perm_r`;;

let rh_resonance_seed_bank = new_definition
 `rh_resonance_seed_bank (n:num) (Es:idx->bool) (S:rh_resonance_seed_bank) <=>
    FINITE (rh_resonance_seed_bank_big_x S) /\
    FINITE (rh_resonance_seed_bank_big_w S) /\
    (!i. i IN rh_resonance_seed_bank_big_w S
         ==> rh_resonance_seed_bank_key S i IN rh_resonance_seed_bank_big_x S) /\
    (!i. i IN rh_resonance_seed_bank_big_x S
         ==> rh_clock_sector (rh_resonance_seed_bank_ix S i)) /\
    (!i. i IN rh_resonance_seed_bank_big_w S
         ==> rh_clock_sector (rh_resonance_seed_bank_iy S i) /\
             rh_clock_sector (rh_resonance_seed_bank_iw S i)) /\
    (!i. i IN rh_resonance_seed_bank_big_x S
         ==> rh_cell (rh_resonance_seed_bank_ux S i)) /\
    (!i. i IN rh_resonance_seed_bank_big_w S
         ==> rh_cell (rh_resonance_seed_bank_uy S i)) /\
    (!i e. i IN rh_resonance_seed_bank_big_w S /\ e IN Es
           ==> (rh_resonance_seed_bank_perm S i e) permutes {j | j < n})`;;

(* ------------------------------------------------------------------------- *)
(* The guarantee of a bank.                                                  *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_seed_bank_valid_at = new_definition
 `rh_resonance_seed_bank_valid_at (n:num) (S:rh_resonance_seed_bank)
     (q:num) (m:num) (C:num) (Z:real) (V:(real^2)view) (out:num->idx->int)
     (kty:K->bool) (bty:B->bool) <=>
    rh_resonance_seed_bank n (rh_view_carrier V) S /\
    &1000 * &q <= rh_resonance_seed_bank_big_m S /\
    rh_resonance_seed_bank_big_m S <= &m pow C /\
    CARD (rh_resonance_seed_bank_big_x S) <= m EXP C /\
    CARD (rh_resonance_seed_bank_big_w S) <= m EXP C /\
    (!i. i IN rh_resonance_seed_bank_big_w S
         ==> rh_clock_triple (&q) (rh_resonance_seed_bank_big_m S)
               (rh_resonance_seed_bank_ix S (rh_resonance_seed_bank_key S i))
               (rh_resonance_seed_bank_iy S i) (rh_resonance_seed_bank_iw S i)) /\
    (!i. i IN rh_resonance_seed_bank_big_x S
         ==> rh_clock_sector_m_bound (rh_resonance_seed_bank_ix S i)
                                     (rh_resonance_seed_bank_big_m S)) /\
    (!P:real^2.
        CARD {i | i IN rh_resonance_seed_bank_big_x S /\
                  rh_clock_sector_interior (rh_resonance_seed_bank_ix S i) P}
        <= 2) /\
    (!i j e. i IN rh_resonance_seed_bank_big_x S /\ j < n /\
             e IN rh_view_carrier V
             ==> rh_width_le (rh_resonance_seed_bank_x S i j e) (log(&m) pow C)) /\
    (!i j e. i IN rh_resonance_seed_bank_big_w S /\ j < n /\
             e IN rh_view_carrier V
             ==> rh_width_le (rh_resonance_seed_bank_y S i j e) (log(&m) pow C)) /\
    (!i j. i IN rh_resonance_seed_bank_big_x S /\ j < n
           ==> rh_view_holds_on (rh_view_center V) (rh_resonance_seed_bank_ux S i)
                                (rh_resonance_seed_bank_x S i j)) /\
    (!i j. i IN rh_resonance_seed_bank_big_w S /\ j < n
           ==> rh_view_holds_on (rh_view_center V) (rh_resonance_seed_bank_uy S i)
                                (rh_resonance_seed_bank_y S i j)) /\
    (!i P. i IN rh_resonance_seed_bank_big_x S /\
           ~rh_clock_sector_interior (rh_resonance_seed_bank_ix S i) P
           ==> Z * norm P <=
               rh_pl_fun (rh_cell_support (rh_resonance_seed_bank_ux S i)) P) /\
    (!i P. i IN rh_resonance_seed_bank_big_w S /\
           ~rh_clock_sector_interior (rh_resonance_seed_bank_iy S i) P
           ==> rh_resonance_seed_bank_big_m S pow 10 * norm P <=
               rh_pl_fun (rh_cell_support (rh_resonance_seed_bank_uy S i)) P) /\
    (!i. i IN rh_resonance_seed_bank_big_w S
         ==> rh_view_holds (rh_view_center V) (&1000 % rh_axis)
                           (rh_resonance_seed_bank_perm S i)) /\
    (!i. i IN rh_resonance_seed_bank_big_w S
         ==> rh_view_holds (rh_view_center V) (--(&1000) % rh_axis)
                           (rh_resonance_seed_bank_perm S i)) /\
    (!j e. j < n /\ e IN rh_view_carrier V
           ==> out j e =
               isum (rh_resonance_seed_bank_big_w S)
                    (\i. rh_resonance_scramble (rh_resonance_seed_bank_perm S i)
                                               (rh_resonance_seed_bank_w S i) j e)) /\
    (!(k:K ring) (A:B ring) alg spec red ph.
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V
        ==> !i j P. i IN rh_resonance_seed_bank_big_w S /\ j < n /\
                    rh_clock_sector_endpoint (rh_resonance_seed_bank_iw S i) P
                    ==> rh_spectral_algebra_pass spec m
                          (rh_core_test_eval red ph
                             (\e. rh_resonance_seed_bank_w S i j e -
                                  rh_resonance_seed_bank_x S
                                    (rh_resonance_seed_bank_key S i) j e *
                                  rh_resonance_seed_bank_y S i j e)) P) /\
    (!(k:K ring) (A:B ring) alg spec red ph.
        rh_spectral_algebra k m A alg spec /\
        rh_core_test k A alg (rh_view_carrier V) red ph /\
        rh_core_test_available k spec m ph V
        ==> !i j P. i IN rh_resonance_seed_bank_big_w S /\ j < n /\
                    rh_momentum_clock_horiz P /\
                    ~rh_clock_sector_endpoint (rh_resonance_seed_bank_iw S i) P
                    ==> rh_spectral_algebra_pass spec m
                          (rh_core_test_eval red ph
                             (rh_resonance_seed_bank_w S i j)) P)`;;

let rh_resonance_seed_bank_raw_z = new_definition
 `rh_resonance_seed_bank_raw_z (m:num) (M:real) = M pow 10`;;

let rh_resonance_seed_bank_split_z = new_definition
 `rh_resonance_seed_bank_split_z (m:num) (M:real) = (&m * M) pow 60`;;

let rh_resonance_seed_bank_raw = new_definition
 `rh_resonance_seed_bank_raw (n:num) (S:rh_resonance_seed_bank)
     (q:num) (m:num) (C:num) (V:(real^2)view) (out:num->idx->int)
     (kty:K->bool) (bty:B->bool) <=>
    rh_resonance_seed_bank_valid_at n S q m C
      (rh_resonance_seed_bank_raw_z m (rh_resonance_seed_bank_big_m S))
      V out kty bty`;;

let rh_resonance_seed_bank_valid = new_definition
 `rh_resonance_seed_bank_valid (n:num) (S:rh_resonance_seed_bank)
     (q:num) (m:num) (C:num) (V:(real^2)view) (out:num->idx->int)
     (kty:K->bool) (bty:B->bool) <=>
    rh_resonance_seed_bank_valid_at n S q m C
      (rh_resonance_seed_bank_split_z m (rh_resonance_seed_bank_big_m S))
      V out kty bty`;;

(* ------------------------------------------------------------------------- *)
(* Pulling signals to different labels.                                      *)
(* ------------------------------------------------------------------------- *)

let rh_resonance_seed_bank_pull = new_definition
 `rh_resonance_seed_bank_pull (S:rh_resonance_seed_bank) (f:idx->idx) =
    rh_resonance_seed_bank_mk (rh_resonance_seed_bank_big_m S)
      (rh_resonance_seed_bank_big_x S) (rh_resonance_seed_bank_big_w S)
      (rh_resonance_seed_bank_key S) (rh_resonance_seed_bank_ix S)
      (rh_resonance_seed_bank_iy S) (rh_resonance_seed_bank_iw S)
      (rh_resonance_seed_bank_ux S) (rh_resonance_seed_bank_uy S)
      (\i j e. rh_resonance_seed_bank_x S i j (f e))
      (\i j e. rh_resonance_seed_bank_y S i j (f e))
      (\i j e. rh_resonance_seed_bank_w S i j (f e))
      (\i e. rh_resonance_seed_bank_perm S i (f e))`;;

let RH_RESONANCE_SEED_BANK_PULL = prove
 (`!n Es Es' (S:rh_resonance_seed_bank) (f:idx->idx).
        rh_resonance_seed_bank n Es S /\ (!e. e IN Es' ==> f e IN Es)
        ==> rh_resonance_seed_bank n Es' (rh_resonance_seed_bank_pull S f)`,
  ASM_SIMP_TAC[rh_resonance_seed_bank; rh_resonance_seed_bank_pull;
    rh_resonance_seed_bank_big_x; rh_resonance_seed_bank_big_w;
    rh_resonance_seed_bank_key; rh_resonance_seed_bank_ix; rh_resonance_seed_bank_iy;
    rh_resonance_seed_bank_iw; rh_resonance_seed_bank_ux; rh_resonance_seed_bank_uy;
    rh_resonance_seed_bank_perm]);;
