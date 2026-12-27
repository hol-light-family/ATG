(* ========================================================================= *)
(* THE STATEMENT OF THE SPECTRAL INEQUALITY, the interface between the       *)
(* analytic part (which proves it: Beal/beal_spectral_bound_inequality.ml)   *)
(* and the bridge (which derives the global inequality of the cyclic part    *)
(* from it: Beal/beal_cyclic_bridge.ml).                                     *)
(*                                                                           *)
(*   :beal_flag                       the type of flags: a unimodular row    *)
(*                                    basis, weight and slope bounds         *)
(*   beal_spectral_flag_alpha fl,     the rows of the basis: int#int         *)
(*     beal_spectral_flag_beta fl                                            *)
(*   beal_spectral_flag_w fl, _c fl,  the other components of a flag         *)
(*     _d fl                                                                 *)
(*   beal_spectral_flag_mk al be w c d  the flag with these components       *)
(*   beal_spectral_flag_cross fl z,   cross, pivot and slope of a pair z of  *)
(*     _pivot fl z, _slope fl z         complex numbers                      *)
(*   beal_spectral_flag_fits_local p f fl z                                  *)
(*                                    the local fit (z measured by f)        *)
(*   beal_spectral_field k            k:complex ring is a number field       *)
(*                                    inside the complex numbers             *)
(*   beal_spectral_place_emb k emb    emb is a choice of embeddings at the   *)
(*                                    finite places (DATA: an absolute value *)
(*                                    on the algebraic numbers above each    *)
(*                                    place)                                 *)
(*   beal_spectral_flag_fits k emb fl v z                                    *)
(*                                    the fit at the place v                 *)
(*   beal_spectral_flag_psi fl bi     the local gain integral on a band      *)
(*   beal_spectral_det2 M             the determinant of a complex 2 by 2    *)
(*                                    matrix                                 *)
(*   beal_spectral_flag_fee fl M      the flag norm penalty determined by    *)
(*                                    the metric M                           *)
(*   beal_spectral_flag_null fl       w, c and d are zero                    *)
(*   beal_spectral_stable k bi flag   stability of a family of flags on a    *)
(*                                    band                                   *)
(*   beal_spectral_delta k v z        delta                                  *)
(*   beal_spectral_theta bi           theta: the sensor comparison fee after *)
(*                                    Gaussian normalization                 *)
(*   s:beal_input (a tuple) with      an input: the data of the spectral     *)
(*     beal_spectral_input k emb s      inequality                           *)
(*   beal_spectral_input_band s, _x s,  its components                       *)
(*     _flag s v, _m s                                                       *)
(*   beal_spectral_input_l s r        the row r (r < m), a pair              *)
(*   beal_spectral_input_slot s ta    the number of the row of ta            *)
(*   beal_spectral_input_rows s       the index set of the rows with two     *)
(*                                    zero rows added (a set of idx)         *)
(*   beal_spectral_input_l_ix s       the rows on that index set: idx->pair  *)
(*   beal_spectral_input_slot_ix s ta   the slot in that index set: idx      *)
(*   beal_spectral_input_xi s sg,     the matrix Xi, j, S, delta and the     *)
(*     _j k s, _s k s v, _delta k s v,  bound of an input                    *)
(*     _bound k s                                                            *)
(*   beal_spectral_inequality         the spectral inequality (CLOSED)       *)
(*                                                                           *)
(* The final theorem of the analytic part is                                 *)
(*   BEAL_SPECTRAL_INEQUALITY : |- beal_spectral_inequality                  *)
(* and the bridge derives the global cyclic inequality from it               *)
(* (BEAL_CYCLIC_BRIDGE, Beal/beal_cyclic_bridge.ml).                         *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The number field is a SUBFIELD OF THE COMPLEX NUMBERS: k:complex ring   *)
(*   with beal_spectral_field k, that is, number_field k and k =             *)
(*   subfield_generated complex_ring t for some set t. Every number field is *)
(*   isomorphic to one of these and all notions below are invariant under    *)
(*   isomorphism. Elements of k, of its integers (ring_of_integers k) and of *)
(*   the algebraic closure (algebraic_numbers) are complex numbers and all   *)
(*   arithmetic is complex arithmetic. A vector with two components is a     *)
(*   pair; a 2 by 2 matrix is a pair of rows.                                *)
(* - The Galois group. The hypotheses of beal_spectral_inequality on the     *)
(*   field are, as in Beal/beal_frobenius.ml: k is Galois over the           *)
(*   rationals, galois_extension (subfield_generated k {},k) I, and totally  *)
(*   complex, real_embeddings k = {}. The Galois group is                    *)
(*   galois_group (subfield_generated k {},k) I (automorphisms of k as maps  *)
(*   complex->complex that are the identity outside k; product o, inverse    *)
(*   inverse), not the set of the complex embeddings that map k to itself:   *)
(*   Beal/beal_frobenius.ml has the Frobenius (beal_frob) in galois_group    *)
(*   and the analytic part multiplies and inverts in that group. The         *)
(*   criterion for Galois by the complex embeddings is the theorem           *)
(*   BEAL_SPECTRAL_GALOIS_IFF of                                             *)
(*   Beal/beal_spectral_support_field.ml, and every complex embedding is the *)
(*   restriction of a group element (BEAL_SPECTRAL_GAL_OF_EMBEDDING          *)
(*   there). The embeddings of k into the complex numbers are                *)
(*   complex_embeddings k.                                                   *)
(* - Places (Tensor/tr_arith_place_defs.ml): the finite places are           *)
(*   tr_arith_fin_place k (the nonzero primes v:complex->bool of the         *)
(*   integers); the residue prime, the absolute value and the weight of v    *)
(*   are tr_arith_fin_place_res_prime k v, tr_arith_fin_place_abv k v,       *)
(*   tr_arith_place_weight k (INR v). A sum over the finite places is        *)
(*   sum (tr_arith_fin_place k): it is 0 when the support is infinite. The   *)
(*   mean over the embeddings is the sum over complex_embeddings k divided   *)
(*   by its cardinality.                                                     *)
(* - The embedding at a place. An embedding of k into the algebraic closure  *)
(*   of the p-adic numbers is represented, as in Beal/beal_cyclic_jets.ml,   *)
(*   by the absolute value it induces: the choice of the embeddings is a     *)
(*   family emb of absolute values on the algebraic numbers, emb v above the *)
(*   residue prime of v (beal_pabs) and equal to the absolute value of v on  *)
(*   k: beal_spectral_place_emb k emb. The family is DATA: every statement   *)
(*   holds for every such family, and the inequality is asserted for every   *)
(*   one. The image of x under the embedding at v is x itself, measured by   *)
(*   emb v. Jets are those of Beal/beal_cyclic_jets.ml (maps on the          *)
(*   algebraic numbers with algebraic values); the proof of the inequality   *)
(*   uses the hypothesis fits for one jet with values in the completion,     *)
(*   through BEAL_JBOUND_CP of Beal/beal_cyclic_jets_cp.ml                   *)
(*   (Beal/beal_spectral_support_analytic.ml has that form).                 *)
(* - Flags. beal_flag is a new type: the tuples (al,be,w,c,d) with al, be    *)
(*   pairs of integers of determinant 1, 0 <= w, 0 <= c, d <= c; these       *)
(*   conditions are theorems without hypothesis. Bands are the type          *)
(*   beal_band of Beal/beal_band.ml. Flags are named fl, bands bi, places v, *)
(*   embeddings sg, elements of the Galois group ta.                         *)
(* - The complex 2 by 2 matrices of beal_spectral_flag_fee and               *)
(*   beal_spectral_input_xi enter only through the determinant and the form  *)
(*   a M^-1 a^T, written with the adjugate:                                  *)
(*   (a0^2 m11 - a0 a1 (m01 + m10) + a1^2 m00) / det M. For a singular M     *)
(*   this is x / Cx(&0) = Cx(&0), and the fee is 0.                          *)
(* - Logarithms. The logarithm is lib_rlog (Tensor/lib_real_log.ml: log(abs  *)
(*   x), 0 at 0) where its argument is a norm or an absolute value that can  *)
(*   vanish (beal_spectral_flag_fee, beal_spectral_delta,                    *)
(*   beal_spectral_input_j), and log where a hypothesis or a type makes the  *)
(*   argument positive (log p for a prime p, beal_spectral_theta, the length *)
(*   of a band).                                                             *)
(* - beal_spectral_flag_psi. The integral over the band [lo,hi) for the      *)
(*   measure du/u is the real_integral over real_interval[lo,hi] of the      *)
(*   integrand divided by u. The integrand is continuous on the interval     *)
(*   (0 < lo), so no guard is needed and                                     *)
(*   the endpoint does not matter. Two other forms are theorems: in the      *)
(*   variable t = log u (BEAL_SPECTRAL_FLAG_PSI_LOG in                       *)
(*   Beal/beal_spectral_basic.ml, for the bridge) and against the density    *)
(*   beal_prof_log_haar over beal_band_set bi                                *)
(*   (BEAL_SPECTRAL_FLAG_PSI_LOG_HAAR in                                     *)
(*   Beal/beal_spectral_support_analytic.ml, for the analytic part).         *)
(* - beal_spectral_flag_fits is not defined through                          *)
(*   beal_spectral_flag_fits_local; BEAL_SPECTRAL_FLAG_FITS_IFF              *)
(*   (Beal/beal_spectral_basic.ml) says they agree. Neither predicate        *)
(*   contains the typing of z (z in k, z algebraic): statements have it as   *)
(*   hypotheses where it is needed.                                          *)
(* - Inputs. An input is a tuple s = (band, x, flag, m, l, slot) of type     *)
(*   beal_input with the validity predicate beal_spectral_input k emb s,     *)
(*   whose conjuncts are the typing (x and the rows in the integers of k)    *)
(*   and the conditions of BEAL_SPECTRAL_INPUT_X_NE_ZERO, _INPUT_FITS,       *)
(*   _INPUT_STABLE, _INPUT_FINITE, _INPUT_SLOT_EQ. THE ROWS: the tuple holds *)
(*   m rows, l r for r < m, and the number slot ta < m of the row of ta. For *)
(*   the analytic part the rows are also given with two zero rows added, at  *)
(*   the end of the file: the index set beal_spectral_input_rows s of idx    *)
(*   codes, the padded matrix beal_spectral_input_l_ix s and the slot        *)
(*   beal_spectral_input_slot_ix s, with BEAL_SPECTRAL_INPUT_L_IX and        *)
(*   BEAL_SPECTRAL_INPUT_SLOT_IX as theorems. The two zero rows do not enter *)
(*   beal_spectral_input_xi (they add 0 to T^H T) and no slot points to      *)
(*   them. Nothing is said about flag v, l r, slot ta for v not a place,     *)
(*   m <= r, ta not in the Galois group.                                     *)
(*                                                                           *)
(* Theorems: BEAL_SPECTRAL_FLAG_EXISTS (the type), _FLAG_DET,                *)
(* _FLAG_W_NONNEG, _FLAG_C_NONNEG, _FLAG_D_LE (the conditions of a flag),    *)
(* _FLAG_MK (the constructor), _FLAG_PSI_CONTINUOUS (the integrand of psi),  *)
(* _FIELD_NUMBER_FIELD, _PLACE_EMB_PABS, _PLACE_EMB_NORM (projections),      *)
(* _INPUT_X_INT, _INPUT_X_NE_ZERO, _INPUT_FITS, _INPUT_STABLE,               *)
(* _INPUT_FINITE, _INPUT_L_INT, _INPUT_SLOT_LT, _INPUT_SLOT_EQ (typing and   *)
(* conditions of an input), _INPUT_ROWS_FINITE, _INPUT_L_IX,                 *)
(* _INPUT_L_IX_INT, _INPUT_SLOT_IX, _INPUT_VSUM_ROWS, _INPUT_XI_IX (the rows *)
(* with the two zero rows).                                                  *)
(* Inputs: Beal/beal_band.ml (the type of bands); Beal/beal_cyclic_jets.ml   *)
(* (beal_pabs, beal_jbound); of the prelude: Tensor/tr_arith_place_defs.ml,  *)
(* Tensor/lib_real_log.ml, Tensor/tr_basic.ml (idx), ANT (number_field,      *)
(* complex_embeddings, real_embeddings), Library/galois.ml.                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 61 of the 65 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_band.ml";;
needs "Beal/beal_cyclic_jets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The type of flags: a unimodular row basis, weight and slope bounds.       *)
(* ------------------------------------------------------------------------- *)

let BEAL_SPECTRAL_FLAG_EXISTS = prove
 (`?t:(int#int)#(int#int)#real#real#real.
        FST(FST t) * SND(FST(SND t)) - SND(FST t) * FST(FST(SND t)) = &1 /\
        &0 <= FST(SND(SND t)) /\
        &0 <= FST(SND(SND(SND t))) /\
        SND(SND(SND(SND t))) <= FST(SND(SND(SND t)))`,
  EXISTS_TAC `((&1:int,&0:int),(&0:int,&1:int),&0:real,&0:real,&0:real)` THEN
  REWRITE_TAC[REAL_LE_REFL] THEN CONV_TAC INT_REDUCE_CONV);;

let BEAL_SPECTRAL_FLAG_TYBIJ = new_type_definition "beal_flag"
  ("beal_flag_abs","beal_flag_rep") BEAL_SPECTRAL_FLAG_EXISTS;;

(* The first row of the basis (its components are FST and SND) *)
let beal_spectral_flag_alpha = new_definition
 `beal_spectral_flag_alpha (fl:beal_flag) = FST(beal_flag_rep fl)`;;

(* The second row of the basis *)
let beal_spectral_flag_beta = new_definition
 `beal_spectral_flag_beta (fl:beal_flag) = FST(SND(beal_flag_rep fl))`;;

let beal_spectral_flag_w = new_definition
 `beal_spectral_flag_w (fl:beal_flag) = FST(SND(SND(beal_flag_rep fl)))`;;

let beal_spectral_flag_c = new_definition
 `beal_spectral_flag_c (fl:beal_flag) =
    FST(SND(SND(SND(beal_flag_rep fl))))`;;

let beal_spectral_flag_d = new_definition
 `beal_spectral_flag_d (fl:beal_flag) =
    SND(SND(SND(SND(beal_flag_rep fl))))`;;

(* The constructor (for valid data: BEAL_SPECTRAL_FLAG_MK) *)
let beal_spectral_flag_mk = new_definition
 `beal_spectral_flag_mk (al:int#int) (be:int#int) (w:real) (c:real) (d:real) =
    beal_flag_abs(al,be,w,c,d)`;;

(* The basis has determinant 1 *)
let BEAL_SPECTRAL_FLAG_DET = prove
 (`!fl. FST(beal_spectral_flag_alpha fl) * SND(beal_spectral_flag_beta fl) -
        SND(beal_spectral_flag_alpha fl) * FST(beal_spectral_flag_beta fl) =
        &1`,
  ASM_SMT_TAC[beal_spectral_flag_alpha; beal_spectral_flag_beta;
    BEAL_SPECTRAL_FLAG_TYBIJ]);;

let BEAL_SPECTRAL_FLAG_W_NONNEG = prove
 (`!fl. &0 <= beal_spectral_flag_w fl`,
  ASM_SMT_TAC[beal_spectral_flag_w; BEAL_SPECTRAL_FLAG_TYBIJ]);;

let BEAL_SPECTRAL_FLAG_C_NONNEG = prove
 (`!fl. &0 <= beal_spectral_flag_c fl`,
  ASM_SMT_TAC[beal_spectral_flag_c; BEAL_SPECTRAL_FLAG_TYBIJ]);;

let BEAL_SPECTRAL_FLAG_D_LE = prove
 (`!fl. beal_spectral_flag_d fl <= beal_spectral_flag_c fl`,
  ASM_SMT_TAC[beal_spectral_flag_d; beal_spectral_flag_c;
    BEAL_SPECTRAL_FLAG_TYBIJ]);;

(* The constructor and the components *)
let BEAL_SPECTRAL_FLAG_MK = prove
 (`!al be w c d.
        FST al * SND be - SND al * FST be = &1 /\
        &0 <= w /\ &0 <= c /\ d <= c
        ==> beal_spectral_flag_alpha(beal_spectral_flag_mk al be w c d) = al /\
            beal_spectral_flag_beta(beal_spectral_flag_mk al be w c d) = be /\
            beal_spectral_flag_w(beal_spectral_flag_mk al be w c d) = w /\
            beal_spectral_flag_c(beal_spectral_flag_mk al be w c d) = c /\
            beal_spectral_flag_d(beal_spectral_flag_mk al be w c d) = d`,
  ASM_SMT_TAC[beal_spectral_flag_alpha; beal_spectral_flag_beta;
    beal_spectral_flag_w; beal_spectral_flag_c; beal_spectral_flag_d;
    beal_spectral_flag_mk; BEAL_SPECTRAL_FLAG_TYBIJ]);;

(* ------------------------------------------------------------------------- *)
(* Cross, pivot and slope of a pair z of complex numbers; the local fit.     *)
(* ------------------------------------------------------------------------- *)

(* cross: alpha 0 * z 1 - alpha 1 * z 0 *)
let beal_spectral_flag_cross = new_definition
 `beal_spectral_flag_cross (fl:beal_flag) (z:complex#complex) =
    Cx(real_of_int(FST(beal_spectral_flag_alpha fl))) * SND z -
    Cx(real_of_int(SND(beal_spectral_flag_alpha fl))) * FST z`;;

(* pivot: z 0 * beta 1 - z 1 * beta 0 *)
let beal_spectral_flag_pivot = new_definition
 `beal_spectral_flag_pivot (fl:beal_flag) (z:complex#complex) =
    FST z * Cx(real_of_int(SND(beal_spectral_flag_beta fl))) -
    SND z * Cx(real_of_int(FST(beal_spectral_flag_beta fl)))`;;

let beal_spectral_flag_slope = new_definition
 `beal_spectral_flag_slope (fl:beal_flag) (z:complex#complex) =
    beal_spectral_flag_cross fl z / beal_spectral_flag_pivot fl z`;;

(* The local fit (z a pair of algebraic numbers measured by f, beal_pabs p   *)
(* f)                                                                        *)
let beal_spectral_flag_fits_local = new_definition
 `beal_spectral_flag_fits_local (p:num) (f:complex->real) (fl:beal_flag)
                                (z:complex#complex) <=>
    ~(beal_spectral_flag_pivot fl z = Cx(&0)) /\
    beal_jbound p f (beal_spectral_flag_slope fl z)
      (beal_spectral_flag_c fl / log(&p))
      (beal_spectral_flag_d fl / log(&p))`;;

(* ------------------------------------------------------------------------- *)
(* The number field and the embeddings at its finite places.                 *)
(* ------------------------------------------------------------------------- *)

(* a number field inside the complex numbers *)
let beal_spectral_field = new_definition
 `beal_spectral_field (k:complex ring) <=>
    number_field k /\ ?t. k = subfield_generated complex_ring t`;;

let BEAL_SPECTRAL_FIELD_NUMBER_FIELD = prove
 (`!k. beal_spectral_field k ==> number_field k`,
  SIMP_TAC[beal_spectral_field]);;

(* a choice of embeddings at the finite places: absolute values on the       *)
(* algebraic numbers                                                         *)
let beal_spectral_place_emb = new_definition
 `beal_spectral_place_emb (k:complex ring)
                          (emb:(complex->bool)->complex->real) <=>
    !v. v IN tr_arith_fin_place k
        ==> beal_pabs (tr_arith_fin_place_res_prime k v) (emb v) /\
            (!x. x IN ring_carrier k
                 ==> emb v x = tr_arith_fin_place_abv k v x)`;;

let BEAL_SPECTRAL_PLACE_EMB_PABS = prove
 (`!k emb v.
        beal_spectral_place_emb k emb /\ v IN tr_arith_fin_place k
        ==> beal_pabs (tr_arith_fin_place_res_prime k v) (emb v)`,
  SIMP_TAC[beal_spectral_place_emb]);;

let BEAL_SPECTRAL_PLACE_EMB_NORM = prove
 (`!k emb v x.
        beal_spectral_place_emb k emb /\ v IN tr_arith_fin_place k /\
        x IN ring_carrier k
        ==> emb v x = tr_arith_fin_place_abv k v x`,
  SIMP_TAC[beal_spectral_place_emb]);;

(* ------------------------------------------------------------------------- *)
(* The fit at a place, psi, the fee, null flags.                             *)
(* ------------------------------------------------------------------------- *)

(* The fit at the place v (z a pair of elements of k) *)
let beal_spectral_flag_fits = new_definition
 `beal_spectral_flag_fits (k:complex ring)
                          (emb:(complex->bool)->complex->real)
                          (fl:beal_flag) (v:complex->bool)
                          (z:complex#complex) <=>
    ~(beal_spectral_flag_pivot fl z = Cx(&0)) /\
    beal_jbound (tr_arith_fin_place_res_prime k v) (emb v)
      (beal_spectral_flag_slope fl z)
      (beal_spectral_flag_c fl / log(&(tr_arith_fin_place_res_prime k v)))
      (beal_spectral_flag_d fl / log(&(tr_arith_fin_place_res_prime k v)))`;;

(* psi: the local gain integral on a band, with Haar measure du/u *)
let beal_spectral_flag_psi = new_definition
 `beal_spectral_flag_psi (fl:beal_flag) (bi:beal_band) =
    real_integral (real_interval[beal_band_lo bi,beal_band_hi bi])
      (\u. min (beal_spectral_flag_w fl)
               (min (&2 * beal_spectral_flag_c fl / u -
                     beal_spectral_flag_w fl)
                    (beal_spectral_flag_d fl / u)) / u)`;;

(* The integrand of psi is continuous on the band (0 < lo) *)
let BEAL_SPECTRAL_FLAG_PSI_CONTINUOUS = prove
 (`!fl bi.
        (\u. min (beal_spectral_flag_w fl)
                 (min (&2 * beal_spectral_flag_c fl / u -
                       beal_spectral_flag_w fl)
                      (beal_spectral_flag_d fl / u)) / u)
        real_continuous_on real_interval[beal_band_lo bi,beal_band_hi bi]`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!x. x IN real_interval[beal_band_lo bi,beal_band_hi bi] ==> ~(x = &0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL; BEAL_BAND_POS];
    ALL_TAC] THEN
  REPEAT(MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_CONST ORELSE
         MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_ID ORELSE
         FIRST_ASSUM ACCEPT_TAC ORELSE
         (MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV THEN REPEAT CONJ_TAC) ORELSE
         (MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN CONJ_TAC) ORELSE
         (MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC) ORELSE
         MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL));;

(* The determinant of a complex 2 by 2 matrix, a pair of rows *)
let beal_spectral_det2 = new_definition
 `beal_spectral_det2 (M:(complex#complex)#(complex#complex)) =
    FST(FST M) * SND(SND M) - SND(FST M) * FST(SND M)`;;

(* The fee: the flag norm penalty determined by the metric M                 *)
(* (log(norm(det M)) / 4 + log(norm(a M^-1 a^T)) / 2, a = alpha)             *)
let beal_spectral_flag_fee = new_definition
 `beal_spectral_flag_fee (fl:beal_flag)
                         (M:(complex#complex)#(complex#complex)) =
    lib_rlog(norm(beal_spectral_det2 M)) / &4 +
    lib_rlog(norm((Cx(real_of_int(FST(beal_spectral_flag_alpha fl))) pow 2 *
                   SND(SND M) -
                   Cx(real_of_int(FST(beal_spectral_flag_alpha fl))) *
                   Cx(real_of_int(SND(beal_spectral_flag_alpha fl))) *
                   (SND(FST M) + FST(SND M)) +
                   Cx(real_of_int(SND(beal_spectral_flag_alpha fl))) pow 2 *
                   FST(FST M)) /
                  beal_spectral_det2 M)) / &2`;;

let beal_spectral_flag_null = new_definition
 `beal_spectral_flag_null (fl:beal_flag) <=>
    beal_spectral_flag_w fl = &0 /\
    beal_spectral_flag_c fl = &0 /\
    beal_spectral_flag_d fl = &0`;;

(* ------------------------------------------------------------------------- *)
(* Stability, delta, theta.                                                  *)
(* ------------------------------------------------------------------------- *)

(* Stability of a family of flags on a band *)
let beal_spectral_stable = new_definition
 `beal_spectral_stable (k:complex ring) (bi:beal_band)
                       (flag:(complex->bool)->beal_flag) <=>
    ?rho. beal_band_width bi < rho /\
          !z. FST z IN ring_carrier k /\ SND z IN ring_carrier k /\
              ~(z = (Cx(&0),Cx(&0)))
              ==> rho <=
                  sum (tr_arith_fin_place k)
                      (\v. tr_arith_place_weight k (INR v) *
                           (if beal_spectral_flag_cross (flag v) z = Cx(&0)
                            then --(beal_spectral_flag_w (flag v)) / &2
                            else beal_spectral_flag_w (flag v) / &2))`;;

(* delta v z (0 at z = 0) *)
let beal_spectral_delta = new_definition
 `beal_spectral_delta (k:complex ring) (v:complex->bool)
                      (z:complex#complex) =
    --(lib_rlog(max (tr_arith_fin_place_abv k v (FST z))
                    (tr_arith_fin_place_abv k v (SND z))))`;;

(* theta: the sensor comparison fee after Gaussian normalization             *)
(* (q = hi / lo > 1)                                                         *)
let beal_spectral_theta = new_definition
 `beal_spectral_theta (bi:beal_band) =
    (&1 - euler_mascheroni +
     (beal_band_hi bi / beal_band_lo bi) /
     (beal_band_hi bi / beal_band_lo bi - &1) *
     log(beal_band_hi bi / beal_band_lo bi) -
     log(beal_band_hi bi / beal_band_lo bi - &1)) / &2 -
    log(&2 * pi * exp(&1)) / &2`;;

(* ------------------------------------------------------------------------- *)
(* Inputs: the data of the spectral inequality.                              *)
(* ------------------------------------------------------------------------- *)

(* The type of an input: (band, x, flag, m, l, slot) *)
new_type_abbrev("beal_input",
 `:beal_band#(complex#complex)#((complex->bool)->beal_flag)#num#
   (num->complex#complex)#((complex->complex)->num)`);;

let beal_spectral_input_band = new_definition
 `beal_spectral_input_band (s:beal_input) = FST s`;;

let beal_spectral_input_x = new_definition
 `beal_spectral_input_x (s:beal_input) = FST(SND s)`;;

let beal_spectral_input_flag = new_definition
 `beal_spectral_input_flag (s:beal_input) = FST(SND(SND s))`;;

let beal_spectral_input_m = new_definition
 `beal_spectral_input_m (s:beal_input) = FST(SND(SND(SND s)))`;;

(* The rows (r < m) *)
let beal_spectral_input_l = new_definition
 `beal_spectral_input_l (s:beal_input) = FST(SND(SND(SND(SND s))))`;;

(* The number of the row of ta *)
let beal_spectral_input_slot = new_definition
 `beal_spectral_input_slot (s:beal_input) = SND(SND(SND(SND(SND s))))`;;

(* The validity of an input: the typing and the conditions on x, the fits,   *)
(* stability, finiteness and the slots                                       *)
let beal_spectral_input = new_definition
 `beal_spectral_input (k:complex ring)
                      (emb:(complex->bool)->complex->real)
                      (s:beal_input) <=>
    FST(beal_spectral_input_x s) IN ring_carrier(ring_of_integers k) /\
    SND(beal_spectral_input_x s) IN ring_carrier(ring_of_integers k) /\
    ~(beal_spectral_input_x s = (Cx(&0),Cx(&0))) /\
    (!v. v IN tr_arith_fin_place k
         ==> beal_spectral_flag_fits k emb (beal_spectral_input_flag s v) v
               (beal_spectral_input_x s)) /\
    beal_spectral_stable k (beal_spectral_input_band s)
                           (beal_spectral_input_flag s) /\
    FINITE {v | v IN tr_arith_fin_place k /\
                ~beal_spectral_flag_null (beal_spectral_input_flag s v)} /\
    (!r. r < beal_spectral_input_m s
         ==> FST(beal_spectral_input_l s r) IN
             ring_carrier(ring_of_integers k) /\
             SND(beal_spectral_input_l s r) IN
             ring_carrier(ring_of_integers k)) /\
    (!ta. ta IN group_carrier(galois_group (subfield_generated k {},k) I)
          ==> beal_spectral_input_slot s ta < beal_spectral_input_m s /\
              beal_spectral_input_l s (beal_spectral_input_slot s ta) =
              (ta(FST(beal_spectral_input_x s)),
               ta(SND(beal_spectral_input_x s))))`;;

(* The typing of x: its components are integers of k *)
let BEAL_SPECTRAL_INPUT_X_INT = prove
 (`!k emb s.
        beal_spectral_input k emb s
        ==> FST(beal_spectral_input_x s) IN ring_carrier(ring_of_integers k) /\
            SND(beal_spectral_input_x s) IN ring_carrier(ring_of_integers k)`,
  SIMP_TAC[beal_spectral_input]);;

let BEAL_SPECTRAL_INPUT_X_NE_ZERO = prove
 (`!k emb s.
        beal_spectral_input k emb s
        ==> ~(beal_spectral_input_x s = (Cx(&0),Cx(&0)))`,
  SIMP_TAC[beal_spectral_input]);;

let BEAL_SPECTRAL_INPUT_FITS = prove
 (`!k emb s v.
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k
        ==> beal_spectral_flag_fits k emb (beal_spectral_input_flag s v) v
              (beal_spectral_input_x s)`,
  SIMP_TAC[beal_spectral_input]);;

let BEAL_SPECTRAL_INPUT_STABLE = prove
 (`!k emb s.
        beal_spectral_input k emb s
        ==> beal_spectral_stable k (beal_spectral_input_band s)
                                   (beal_spectral_input_flag s)`,
  SIMP_TAC[beal_spectral_input]);;

let BEAL_SPECTRAL_INPUT_FINITE = prove
 (`!k emb s.
        beal_spectral_input k emb s
        ==> FINITE {v | v IN tr_arith_fin_place k /\
                        ~beal_spectral_flag_null
                           (beal_spectral_input_flag s v)}`,
  SIMP_TAC[beal_spectral_input]);;

(* The typing of the rows of L *)
let BEAL_SPECTRAL_INPUT_L_INT = prove
 (`!k emb s r.
        beal_spectral_input k emb s /\ r < beal_spectral_input_m s
        ==> FST(beal_spectral_input_l s r) IN
            ring_carrier(ring_of_integers k) /\
            SND(beal_spectral_input_l s r) IN
            ring_carrier(ring_of_integers k)`,
  SIMP_TAC[beal_spectral_input]);;

(* The typing of slot: it points to one of the first m rows *)
let BEAL_SPECTRAL_INPUT_SLOT_LT = prove
 (`!k emb s ta.
        beal_spectral_input k emb s /\
        ta IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> beal_spectral_input_slot s ta < beal_spectral_input_m s`,
  SIMP_TAC[beal_spectral_input]);;

let BEAL_SPECTRAL_INPUT_SLOT_EQ = prove
 (`!k emb s ta.
        beal_spectral_input k emb s /\
        ta IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> beal_spectral_input_l s (beal_spectral_input_slot s ta) =
            (ta(FST(beal_spectral_input_x s)),
             ta(SND(beal_spectral_input_x s)))`,
  SIMP_TAC[beal_spectral_input]);;

(* ------------------------------------------------------------------------- *)
(* The matrix Xi (1 + T^H T for the embedding sg, T the image of the rows    *)
(* under sg), j, S, delta and the bound.                                     *)
(* ------------------------------------------------------------------------- *)

(* Xi sg, as the pair of its rows *)
let beal_spectral_input_xi = new_definition
 `beal_spectral_input_xi (s:beal_input) (sg:complex->complex) =
    ((Cx(&1) +
      vsum {r | r < beal_spectral_input_m s}
           (\r. cnj(sg(FST(beal_spectral_input_l s r))) *
                sg(FST(beal_spectral_input_l s r))),
      vsum {r | r < beal_spectral_input_m s}
           (\r. cnj(sg(FST(beal_spectral_input_l s r))) *
                sg(SND(beal_spectral_input_l s r)))),
     (vsum {r | r < beal_spectral_input_m s}
           (\r. cnj(sg(SND(beal_spectral_input_l s r))) *
                sg(FST(beal_spectral_input_l s r))),
      Cx(&1) +
      vsum {r | r < beal_spectral_input_m s}
           (\r. cnj(sg(SND(beal_spectral_input_l s r))) *
                sg(SND(beal_spectral_input_l s r)))))`;;

let beal_spectral_input_j = new_definition
 `beal_spectral_input_j (k:complex ring) (s:beal_input) =
    sum (complex_embeddings k)
        (\sg. lib_rlog(norm(beal_spectral_det2(beal_spectral_input_xi s sg)))
              / &2) /
    &(CARD(complex_embeddings k))`;;

(* S v: the mean over the embeddings of the fee of the flag at v *)
let beal_spectral_input_s = new_definition
 `beal_spectral_input_s (k:complex ring) (s:beal_input) (v:complex->bool) =
    sum (complex_embeddings k)
        (\sg. beal_spectral_flag_fee (beal_spectral_input_flag s v)
                                     (beal_spectral_input_xi s sg)) /
    &(CARD(complex_embeddings k))`;;

(* delta v, at x *)
let beal_spectral_input_delta = new_definition
 `beal_spectral_input_delta (k:complex ring) (s:beal_input)
                            (v:complex->bool) =
    beal_spectral_delta k v (beal_spectral_input_x s)`;;

let beal_spectral_input_bound = new_definition
 `beal_spectral_input_bound (k:complex ring) (s:beal_input) <=>
    sum (tr_arith_fin_place k)
        (\v. tr_arith_place_weight k (INR v) *
             (beal_spectral_flag_psi (beal_spectral_input_flag s v)
                                     (beal_spectral_input_band s) +
              &2 * beal_band_width (beal_spectral_input_band s) *
              beal_spectral_input_delta k s v -
              beal_spectral_flag_w (beal_spectral_input_flag s v) *
              beal_spectral_input_s k s v)) <=
    beal_band_width (beal_spectral_input_band s) *
    (beal_spectral_input_j k s +
     &2 * beal_band_len (beal_spectral_input_band s) +
     &4 * beal_spectral_theta (beal_spectral_input_band s))`;;

(* ------------------------------------------------------------------------- *)
(* The spectral inequality. The hypotheses are: k is a number field inside   *)
(* the complex numbers, Galois over the rationals and totally complex; the   *)
(* choice of the embeddings at the finite places; the validity of the        *)
(* input.                                                                    *)
(* ------------------------------------------------------------------------- *)

let beal_spectral_inequality = new_definition
 `beal_spectral_inequality <=>
    !k emb s.
        beal_spectral_field k /\
        galois_extension (subfield_generated k {},k) I /\
        real_embeddings k = {} /\
        beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s
        ==> beal_spectral_input_bound k s`;;

(* ------------------------------------------------------------------------- *)
(* The rows with two zero rows added, for the analytic part: the index set   *)
(* ixsum (ixnums m) (ixnums 2) as a set of idx codes, the matrix on it (the  *)
(* rows l r at ixinl (Ixn r), zero at ixinr j) and the slot as an element of *)
(* it.                                                                       *)
(* ------------------------------------------------------------------------- *)

let beal_spectral_input_rows = new_definition
 `beal_spectral_input_rows (s:beal_input) =
    ixsum (ixnums (beal_spectral_input_m s)) (ixnums 2)`;;

(* The rows as a function on beal_spectral_input_rows s *)
let beal_spectral_input_l_ix = new_definition
 `beal_spectral_input_l_ix (s:beal_input) =
    ixcase (\i. beal_spectral_input_l s (@r. i = Ixn r))
           (\j:idx. (Cx(&0),Cx(&0)))`;;

(* The slot as a function into beal_spectral_input_rows s *)
let beal_spectral_input_slot_ix = new_definition
 `beal_spectral_input_slot_ix (s:beal_input) (ta:complex->complex) =
    ixinl(Ixn(beal_spectral_input_slot s ta))`;;

(* The index set is finite, with m + 2 elements *)
let BEAL_SPECTRAL_INPUT_ROWS_FINITE = prove
 (`!s. FINITE(beal_spectral_input_rows s) /\
       CARD(beal_spectral_input_rows s) = beal_spectral_input_m s + 2`,
  SIMP_TAC[beal_spectral_input_rows; TR_BASIC_FINITE_IXSUM;
           TR_BASIC_CARD_IXSUM; TR_BASIC_FINITE_IXNUMS;
           TR_BASIC_CARD_IXNUMS]);;

(* The values of the padded matrix (for all r and j) *)
let BEAL_SPECTRAL_INPUT_L_IX = prove
 (`(!s r. beal_spectral_input_l_ix s (ixinl(Ixn r)) =
          beal_spectral_input_l s r) /\
   (!s j. beal_spectral_input_l_ix s (ixinr j) = (Cx(&0),Cx(&0)))`,
  REWRITE_TAC[beal_spectral_input_l_ix; TR_BASIC_IXCASE;
              TR_BASIC_IDX_INJ] THEN
  ASM_SMT_TAC[]);;

(* The typing of the padded matrix: its entries are integers of k *)
let BEAL_SPECTRAL_INPUT_L_IX_INT = prove
 (`!k emb s i.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        i IN beal_spectral_input_rows s
        ==> FST(beal_spectral_input_l_ix s i) IN
            ring_carrier(ring_of_integers k) /\
            SND(beal_spectral_input_l_ix s i) IN
            ring_carrier(ring_of_integers k)`,
  ASM_SMT_TAC[beal_spectral_input_rows; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXNUMS;
    BEAL_SPECTRAL_INPUT_L_IX; BEAL_SPECTRAL_INPUT_L_INT; RING_0;
    RING_OF_INTEGERS; beal_spectral_field; SUBFIELD_GENERATED;
    COMPLEX_RING_CLAUSES]);;

(* The row at the slot of ta is the image of x under ta; the typing of the *)
(* slot *)
let BEAL_SPECTRAL_INPUT_SLOT_IX = prove
 (`!k emb s ta.
        beal_spectral_input k emb s /\
        ta IN group_carrier(galois_group (subfield_generated k {},k) I)
        ==> beal_spectral_input_slot_ix s ta IN beal_spectral_input_rows s /\
            beal_spectral_input_l_ix s (beal_spectral_input_slot_ix s ta) =
            (ta(FST(beal_spectral_input_x s)),
             ta(SND(beal_spectral_input_x s)))`,
  ASM_SMT_TAC[beal_spectral_input_slot_ix; beal_spectral_input_rows;
    BEAL_SPECTRAL_INPUT_L_IX; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IN_IXNUMS;
    beal_spectral_input]);;

(* A sum over beal_spectral_input_rows s of a function of the row that       *)
(* vanishes at the zero row is the sum over the first m rows (the two zero   *)
(* rows add nothing)                                                         *)
let BEAL_SPECTRAL_INPUT_VSUM_ROWS = prove
 (`!s (h:complex#complex->complex).
        h(Cx(&0),Cx(&0)) = Cx(&0)
        ==> vsum (beal_spectral_input_rows s)
                 (\i. h(beal_spectral_input_l_ix s i)) =
            vsum {r | r < beal_spectral_input_m s}
                 (\r. h(beal_spectral_input_l s r))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_spectral_input_rows; ixsum; ixnums] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[DISJOINT; IN_IMAGE;
      TR_BASIC_IXSUM_INJ];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GSYM IMAGE_o; VSUM_IMAGE; FINITE_NUMSEG_LT; TR_BASIC_IXSUM_INJ;
    TR_BASIC_IDX_INJ; o_DEF; BEAL_SPECTRAL_INPUT_L_IX] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0; VECTOR_ADD_RID]);;

(* Xi over beal_spectral_input_rows s: Xi sg = 1 + T^H T with                *)
(* T r = (sg (L r 0), sg (L r 1)). The zero rows add 0 when sg (Cx(&0)) =    *)
(* Cx(&0), as for every complex embedding of a field inside C.               *)
let BEAL_SPECTRAL_INPUT_XI_IX = prove
 (`!s sg.
        sg(Cx(&0)) = Cx(&0)
        ==> beal_spectral_input_xi s sg =
            ((Cx(&1) +
              vsum (beal_spectral_input_rows s)
                   (\i. cnj(sg(FST(beal_spectral_input_l_ix s i))) *
                        sg(FST(beal_spectral_input_l_ix s i))),
              vsum (beal_spectral_input_rows s)
                   (\i. cnj(sg(FST(beal_spectral_input_l_ix s i))) *
                        sg(SND(beal_spectral_input_l_ix s i)))),
             (vsum (beal_spectral_input_rows s)
                   (\i. cnj(sg(SND(beal_spectral_input_l_ix s i))) *
                        sg(FST(beal_spectral_input_l_ix s i))),
              Cx(&1) +
              vsum (beal_spectral_input_rows s)
                   (\i. cnj(sg(SND(beal_spectral_input_l_ix s i))) *
                        sg(SND(beal_spectral_input_l_ix s i)))))`,
  ASM_SIMP_TAC[beal_spectral_input_xi; BEAL_SPECTRAL_INPUT_VSUM_ROWS;
    COMPLEX_MUL_RZERO]);;

type_invention_error := false;;
