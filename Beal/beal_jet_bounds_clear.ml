(* ========================================================================= *)
(* The hot and cold coefficients of an input in the row of a slot (pivot     *)
(* and cross of the flag at a place), the slot of the prism at a frequency   *)
(* shift, and the CLEARING of the slope at a place: a common pivot           *)
(* coefficient, a clearing Teichmuller representative and a cleared slope    *)
(* jet t0 + xi t1 with the divisibilities by the squares of the branch       *)
(* parameters; clearings exist.                                              *)
(*                                                                           *)
(*   beal_jets_hot s v ta, beal_jets_cold s v ta                             *)
(*                               the hot and the cold coefficient in the     *)
(*                               row of the slot (complex numbers;           *)
(*                               BEAL_JETS_HOT, BEAL_JETS_COLD: integers     *)
(*                               of k)                                       *)
(*   beal_jets_branch k e m ta   the slot in the prism for the frequency     *)
(*                               shift m (BEAL_JETS_BRANCH)                  *)
(*   beal_jets_prism_at_least k p av P x c                                   *)
(*   cl:beal_clearing = real#R#R#R#R                                         *)
(*                               a clearing: the tuple (Z,a,z,t0,t1), with   *)
(*                               beal_jets_clearing k emb s v P m cl         *)
(*   beal_jets_clearing_big_z cl, _a cl, _z cl, _t0 cl, _t1 cl               *)
(*                               its components                              *)
(*                               (BEAL_JETS_CLEARING_CLAUSES)                *)
(*   BEAL_JETS_CLEARING_NONNEG, _SHIFT, _A, _A_NE, _A_W, _TEICH, _NE, _W,    *)
(*   _VALUE, _DERIV, _ALPHA, _BETA                                           *)
(*                               the conditions of a clearing                *)
(*   BEAL_JETS_CLEARING_ROW, _AT_LEAST, _EXISTS_CLEARING                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The input puts the file at the type complex (header of                  *)
(*   Beal/beal_spectral.ml): k:complex ring with beal_spectral_field k, the  *)
(*   family emb of absolute values with beal_spectral_place_emb k emb,       *)
(*   s:beal_input with beal_spectral_input k emb s, v IN                     *)
(*   tr_arith_fin_place k; the Galois group is galois_group                  *)
(*   (subfield_generated k {},k) I. The prime is                             *)
(*   tr_arith_fin_place_res_prime k v and THE PLACE DATUM IS THAT OF THE     *)
(*   INPUT: the embedding is \x. x and the absolute value is emb v           *)
(*   (BEAL_PLACE_ABS_EMB_ID), because the condition beal_spectral_flag_fits  *)
(*   of the input speaks of emb v; so the prism is P with                    *)
(*   beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P, its     *)
(*   type written out (the abbreviation beal_prism has the type variable     *)
(*   K), and the embedding of ta is beal_jets_emb k (\x. x) ta.              *)
(* - beal_jets_hot and beal_jets_cold are complex numbers (elements of the   *)
(*   integers of k for a valid input); the row of ta is                      *)
(*   beal_spectral_input_l s (beal_spectral_input_slot s ta), the row of ta  *)
(*   among the first m rows.                                                 *)
(* - beal_jets_branch, beal_jets_prism_at_least and                          *)
(*   BEAL_JETS_CLEARING_AT_LEAST are generic in the field (k:K ring);        *)
(*   beal_jets_branch takes the embedding e of a place datum. A slot (m,sg)  *)
(*   is the pair with sg IN complex_embeddings k; the slots are the          *)
(*   i IN beal_jets_slot k.                                                  *)
(* - A clearing has data in the ring of the prism: a TUPLE with the          *)
(*   validity predicate beal_jets_clearing, whose conjuncts are the          *)
(*   conditions listed above, in that order (a is in the ring; z, t0, t1     *)
(*   are in the ring as Teichmuller elements). The component Z is            *)
(*   beal_jets_clearing_big_z, the component z is beal_jets_clearing_z.      *)
(* - The derivation of a prism is beal_jets_prism_d P; its two rules are     *)
(*   BEAL_JETS_PRISM_D_ADD, _D_MUL of Beal/beal_jets_prism.ml.               *)
(* - BEAL_JETS_CLEARING_ROW: the witnesses r, x are elements of k (complex   *)
(*   numbers), their norms are emb v, and the derivation of x is             *)
(*   beal_jets_prism_d P x, measured by pbeal_cnorm (emb v) (the derivation  *)
(*   of a prism is defined on the algebraic numbers: header of               *)
(*   Beal/beal_jets_prism.ml). The logarithm of the norm of r is log (r is   *)
(*   not zero).                                                              *)
(* - The place datum is fixed (see above): a user with a prism available     *)
(*   at another datum (e,av) cannot use these clearings, and none does: at   *)
(*   the type complex the datum is that of the input.                        *)
(* - BEAL_JETS_CLEARING_AT_LEAST: the branch sg is in complex_embeddings k.  *)
(* Inputs: Beal/beal_jet_bounds_folding.ml (beal_jets_factor; through it     *)
(* Beal/beal_spectral_basic.ml: inputs, flags),                              *)
(* Beal/beal_jet_bounds_lower.ml (beal_jets_emb; through it the frames and   *)
(* the prism).                                                               *)
(* Auxiliary lemmas (prefix BEAL_JB_CLEAR_): BEAL_JB_CLEAR_EMB_FLAG (the     *)
(* branch of ta applied to the pivot and the cross of the row of ta gives    *)
(* those of x), _RING_ALPHA, _RING_BETA (the two ring identities behind      *)
(* BEAL_JETS_CLEARING_ALPHA and _BETA), _SMALL_ELEMENT (C_p has elements of  *)
(* arbitrarily small positive norm: a power of p), _EV (the evaluations of   *)
(* the products of Teichmuller lifts), _CONSTRUCT (the construction of       *)
(* BEAL_JETS_CLEARING_EXISTS_CLEARING for an arbitrary prism, field and      *)
(* family of branches; the theorem is its instance at the Galois group).     *)
(* Arithmetic priority: real. The natural-number binder m is annotated.      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jet_bounds_folding.ml";;
needs "Beal/beal_jet_bounds_lower.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Hot and cold coefficients, branches.                                      *)
(* ------------------------------------------------------------------------- *)

(* The hot coefficient in the row of the slot *)
let beal_jets_hot = new_definition
 `beal_jets_hot (s:beal_input) (v:complex->bool) (ta:complex->complex) =
    beal_spectral_flag_pivot (beal_spectral_input_flag s v)
      (beal_spectral_input_l s (beal_spectral_input_slot s ta))`;;

(* It is an integer of k *)
let BEAL_JETS_HOT = prove
 (`!k emb s v ta.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_jets_hot s v ta IN ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[beal_jets_hot] THEN
  MESON_TAC[BEAL_SPECTRAL_FLAG_INT_CLOSED; BEAL_SPECTRAL_INPUT_L_INT;
            BEAL_SPECTRAL_INPUT_SLOT_LT]);;

(* The cold coefficient in the row of the slot *)
let beal_jets_cold = new_definition
 `beal_jets_cold (s:beal_input) (v:complex->bool) (ta:complex->complex) =
    beal_spectral_flag_cross (beal_spectral_input_flag s v)
      (beal_spectral_input_l s (beal_spectral_input_slot s ta))`;;

(* It is an integer of k *)
let BEAL_JETS_COLD = prove
 (`!k emb s v ta.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_jets_cold s v ta IN ring_carrier (ring_of_integers k)`,
  REWRITE_TAC[beal_jets_cold] THEN
  MESON_TAC[BEAL_SPECTRAL_FLAG_INT_CLOSED; BEAL_SPECTRAL_INPUT_L_INT;
            BEAL_SPECTRAL_INPUT_SLOT_LT]);;

(* The slot in the prism for the frequency shift m *)
let beal_jets_branch = new_definition
 `beal_jets_branch (k:K ring) (e:K->complex) (m:num) (ta:K->K) =
    (m,beal_jets_emb k e ta)`;;

(* It is a slot, with shift m *)
let BEAL_JETS_BRANCH = prove
 (`!(k:K ring) v e av (m:num) ta.
        beal_place_abs_emb k v e av /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> beal_jets_branch k e m ta IN beal_jets_slot k /\
            FST (beal_jets_branch k e m ta) = m`,
  REWRITE_TAC[beal_jets_branch; BEAL_JETS_SLOT] THEN
  MESON_TAC[BEAL_JETS_EMB]);;

(* ------------------------------------------------------------------------- *)
(* Clearings.                                                                *)
(* ------------------------------------------------------------------------- *)

let beal_jets_prism_at_least = new_definition
 `beal_jets_prism_at_least (k:K ring) (p:num) (av:complex->real)
                           (P:beal_prism) (x:R) (c:real) <=>
    beal_jets_prism_is_teich P x /\
    (~(x = ring_0 (beal_jets_prism_ring P))
     ==> !i. i IN beal_jets_slot k ==> c <= beal_jets_prism_w p av P i x)`;;

(* The type of a clearing: (Z, a, z, t0, t1) *)
new_type_abbrev("beal_clearing",`:real#R#R#R#R`);;

let beal_jets_clearing_big_z = new_definition
 `beal_jets_clearing_big_z (cl:beal_clearing) = FST cl`;;

(* Common pivot coefficient, after clearing once *)
let beal_jets_clearing_a = new_definition
 `beal_jets_clearing_a (cl:beal_clearing) = FST(SND cl)`;;

(* Clearing Teichmuller representative *)
let beal_jets_clearing_z = new_definition
 `beal_jets_clearing_z (cl:beal_clearing) = FST(SND(SND cl))`;;

(* Cleared slope jet t0 + xi t1 *)
let beal_jets_clearing_t0 = new_definition
 `beal_jets_clearing_t0 (cl:beal_clearing) = FST(SND(SND(SND cl)))`;;

let beal_jets_clearing_t1 = new_definition
 `beal_jets_clearing_t1 (cl:beal_clearing) = SND(SND(SND(SND cl)))`;;

(* The components of an explicit clearing *)
let BEAL_JETS_CLEARING_CLAUSES = prove
 (`!(zz:real) (a:R) (z:R) (t0:R) (t1:R).
        beal_jets_clearing_big_z (zz,a,z,t0,t1) = zz /\
        beal_jets_clearing_a (zz,a,z,t0,t1) = a /\
        beal_jets_clearing_z (zz,a,z,t0,t1) = z /\
        beal_jets_clearing_t0 (zz,a,z,t0,t1) = t0 /\
        beal_jets_clearing_t1 (zz,a,z,t0,t1) = t1`,
  REWRITE_TAC[beal_jets_clearing_big_z; beal_jets_clearing_a;
              beal_jets_clearing_z; beal_jets_clearing_t0;
              beal_jets_clearing_t1]);;

(* The type beal_prism of a prism over the complex numbers.                  *)
new_type_abbrev("beal_prism_cx",
  `:R ring#(complex->R)#(num#(complex->complex)->R->cp)#(R->bool)#(num->cp->R)#(num->
    R)#(num#(complex->complex)->R)#(complex->cp)`);;

(* A clearing. The conjuncts, in the order of the projections                *)
(* BEAL_JETS_CLEARING_NONNEG, _SHIFT, _A, _A_NE, _A_W, _TEICH, _NE, _W,      *)
(* _VALUE, _DERIV, _ALPHA, _BETA                                             *)
let beal_jets_clearing = new_definition
 `beal_jets_clearing (k:complex ring) (emb:(complex->bool)->complex->real)
                     (s:beal_input) (v:complex->bool)
                     (P:beal_prism_cx)
                     (m:num) (cl:beal_clearing) <=>
    &0 <= beal_jets_clearing_big_z cl /\
    &0 <= beal_jets_clearing_big_z cl + beal_spectral_flag_d (beal_spectral_input_flag s v) /\
    beal_jets_clearing_a cl IN ring_carrier (beal_jets_prism_ring P) /\
    (!sg. sg IN complex_embeddings k
          ==> ~(beal_jets_prism_ev P (m,sg) (beal_jets_clearing_a cl) =
                ring_0 (pbeal_cp (emb v)))) /\
    (!sg. sg IN complex_embeddings k
          ==> beal_jets_prism_w (tr_arith_fin_place_res_prime k v) (emb v) P
            (m,sg) (beal_jets_clearing_a cl) =
              (beal_jets_clearing_big_z cl + beal_spectral_input_delta k s v) /
              beal_jets_factor (tr_arith_fin_place_res_prime k v) m) /\
    beal_jets_prism_is_teich P (beal_jets_clearing_z cl) /\
    ~(beal_jets_clearing_z cl = ring_0 (beal_jets_prism_ring P)) /\
    (!i. i IN beal_jets_slot k
         ==> beal_jets_prism_w (tr_arith_fin_place_res_prime k v) (emb v) P
           i (beal_jets_clearing_z cl) =
             beal_jets_clearing_big_z cl / beal_jets_factor (tr_arith_fin_place_res_prime k v) m) /\
    beal_jets_prism_at_least k (tr_arith_fin_place_res_prime k v) (emb v) P (beal_jets_clearing_t0 cl)
      ((beal_jets_clearing_big_z cl + beal_spectral_flag_c (beal_spectral_input_flag s v)) /
       beal_jets_factor (tr_arith_fin_place_res_prime k v) m) /\
    beal_jets_prism_at_least k (tr_arith_fin_place_res_prime k v) (emb v) P (beal_jets_clearing_t1 cl)
      ((beal_jets_clearing_big_z cl + beal_spectral_flag_d (beal_spectral_input_flag s v)) /
       beal_jets_factor (tr_arith_fin_place_res_prime k v) m) /\
    (!ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I)
          ==> ring_divides (beal_jets_prism_ring P)
                (ring_pow (beal_jets_prism_ring P)
                  (beal_jets_prism_eta P (beal_jets_branch k (\x. x) m ta)) 2)
                (ring_sub (beal_jets_prism_ring P)
                   (ring_mul (beal_jets_prism_ring P)
                      (ring_pow (beal_jets_prism_ring P) (beal_jets_clearing_z cl) 2)
                      (beal_jets_prism_of P (beal_jets_hot s v ta)))
                   (ring_mul (beal_jets_prism_ring P)
                     (beal_jets_clearing_a cl) (beal_jets_clearing_z cl)))) /\
    (!ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I)
          ==> ring_divides (beal_jets_prism_ring P)
                (ring_pow (beal_jets_prism_ring P)
                  (beal_jets_prism_eta P (beal_jets_branch k (\x. x) m ta)) 2)
                (ring_sub (beal_jets_prism_ring P)
                   (ring_mul (beal_jets_prism_ring P)
                      (ring_pow (beal_jets_prism_ring P) (beal_jets_clearing_z cl) 2)
                      (beal_jets_prism_of P (beal_jets_cold s v ta)))
                   (ring_mul (beal_jets_prism_ring P) (beal_jets_clearing_a cl)
                      (ring_add (beal_jets_prism_ring P) (beal_jets_clearing_t0 cl)
                         (ring_mul (beal_jets_prism_ring P)
                            (beal_jets_prism_xi P m) (beal_jets_clearing_t1 cl))))))`;;

let BEAL_JETS_CLEARING_NONNEG = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_jets_clearing k emb s v P m cl
        ==> &0 <= beal_jets_clearing_big_z cl`,
  ASM_SMT_TAC[beal_jets_clearing]);;

let BEAL_JETS_CLEARING_SHIFT = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_jets_clearing k emb s v P m cl
        ==> &0 <= beal_jets_clearing_big_z cl + beal_spectral_flag_d (beal_spectral_input_flag s v)`,
  ASM_SMT_TAC[beal_jets_clearing]);;

(* a is in the ring of the prism *)
let BEAL_JETS_CLEARING_A = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_jets_clearing k emb s v P m cl
        ==> beal_jets_clearing_a cl IN ring_carrier (beal_jets_prism_ring P)`,
  ASM_SMT_TAC[beal_jets_clearing]);;

let BEAL_JETS_CLEARING_A_NE = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_jets_clearing k emb s v P m cl
        ==> (!sg. sg IN complex_embeddings k
                  ==> ~(beal_jets_prism_ev P (m,sg) (beal_jets_clearing_a cl) =
                        ring_0 (pbeal_cp (emb v))))`,
  ASM_SMT_TAC[beal_jets_clearing]);;

let BEAL_JETS_CLEARING_A_W = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_jets_clearing k emb s v P m cl
        ==> (!sg. sg IN complex_embeddings k
                  ==> beal_jets_prism_w (tr_arith_fin_place_res_prime k v) (emb v) P
                    (m,sg) (beal_jets_clearing_a cl) =
                      (beal_jets_clearing_big_z cl + beal_spectral_input_delta k s v) /
                      beal_jets_factor (tr_arith_fin_place_res_prime k v) m)`,
  ASM_SMT_TAC[beal_jets_clearing]);;

let BEAL_JETS_CLEARING_TEICH = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_jets_clearing k emb s v P m cl
        ==> beal_jets_prism_is_teich P (beal_jets_clearing_z cl)`,
  ASM_SMT_TAC[beal_jets_clearing]);;

let BEAL_JETS_CLEARING_NE = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_jets_clearing k emb s v P m cl
        ==> ~(beal_jets_clearing_z cl = ring_0 (beal_jets_prism_ring P))`,
  ASM_SMT_TAC[beal_jets_clearing]);;

let BEAL_JETS_CLEARING_W = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_jets_clearing k emb s v P m cl
        ==> (!i. i IN beal_jets_slot k
                 ==> beal_jets_prism_w (tr_arith_fin_place_res_prime k v) (emb v) P
                   i (beal_jets_clearing_z cl) =
                     beal_jets_clearing_big_z cl / beal_jets_factor (tr_arith_fin_place_res_prime k v) m)`,
  ASM_SMT_TAC[beal_jets_clearing]);;

let BEAL_JETS_CLEARING_VALUE = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_jets_clearing k emb s v P m cl
        ==> beal_jets_prism_at_least k (tr_arith_fin_place_res_prime k v) (emb v) P (beal_jets_clearing_t0 cl)
              ((beal_jets_clearing_big_z cl + beal_spectral_flag_c (beal_spectral_input_flag s v)) /
               beal_jets_factor (tr_arith_fin_place_res_prime k v) m)`,
  ASM_SMT_TAC[beal_jets_clearing]);;

let BEAL_JETS_CLEARING_DERIV = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_jets_clearing k emb s v P m cl
        ==> beal_jets_prism_at_least k (tr_arith_fin_place_res_prime k v) (emb v) P (beal_jets_clearing_t1 cl)
              ((beal_jets_clearing_big_z cl + beal_spectral_flag_d (beal_spectral_input_flag s v)) /
               beal_jets_factor (tr_arith_fin_place_res_prime k v) m)`,
  ASM_SMT_TAC[beal_jets_clearing]);;

let BEAL_JETS_CLEARING_ALPHA = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_jets_clearing k emb s v P m cl
        ==> (!ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I)
                  ==> ring_divides (beal_jets_prism_ring P)
                        (ring_pow (beal_jets_prism_ring P)
                          (beal_jets_prism_eta P (beal_jets_branch k (\x. x) m ta)) 2)
                        (ring_sub (beal_jets_prism_ring P)
                           (ring_mul (beal_jets_prism_ring P)
                              (ring_pow (beal_jets_prism_ring P) (beal_jets_clearing_z cl) 2)
                              (beal_jets_prism_of P (beal_jets_hot s v ta)))
                           (ring_mul (beal_jets_prism_ring P)
                             (beal_jets_clearing_a cl) (beal_jets_clearing_z cl))))`,
  ASM_SMT_TAC[beal_jets_clearing]);;

let BEAL_JETS_CLEARING_BETA = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num) (cl:beal_clearing).
        beal_jets_clearing k emb s v P m cl
        ==> (!ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I)
                  ==> ring_divides (beal_jets_prism_ring P)
                        (ring_pow (beal_jets_prism_ring P)
                          (beal_jets_prism_eta P (beal_jets_branch k (\x. x) m ta)) 2)
                        (ring_sub (beal_jets_prism_ring P)
                           (ring_mul (beal_jets_prism_ring P)
                              (ring_pow (beal_jets_prism_ring P) (beal_jets_clearing_z cl) 2)
                              (beal_jets_prism_of P (beal_jets_cold s v ta)))
                           (ring_mul (beal_jets_prism_ring P) (beal_jets_clearing_a cl)
                              (ring_add (beal_jets_prism_ring P) (beal_jets_clearing_t0 cl)
                                 (ring_mul (beal_jets_prism_ring P)
                                    (beal_jets_prism_xi P m) (beal_jets_clearing_t1 cl))))))`,
  ASM_SMT_TAC[beal_jets_clearing]);;

let BEAL_JB_CLEAR_EMB_FLAG = prove
 (`!k fl z ta.
        beal_spectral_field k /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        FST z IN ring_carrier k /\ SND z IN ring_carrier k
        ==> beal_jets_emb k (\x. x) ta
              (beal_spectral_flag_pivot fl (ta (FST z),ta (SND z))) =
            beal_spectral_flag_pivot fl z /\
            beal_jets_emb k (\x. x) ta
              (beal_spectral_flag_cross fl (ta (FST z),ta (SND z))) =
            beal_spectral_flag_cross fl z`,
  ASM_SMT_TAC[BEAL_SPECTRAL_GAL_HOM; BEAL_SPECTRAL_FLAG_MAP_PIVOT; BEAL_SPECTRAL_FLAG_MAP_CROSS;
    BEAL_SPECTRAL_FLAG_CLOSED; BEAL_JETS_EMB_APPLY; PERMUTES_INVERSES; GALOIS_GROUP_PERMUTES]);;

(* The common row of the slots at the place *)
let BEAL_JETS_CLEARING_ROW = prove
 (`!k emb s v (P:beal_prism_cx).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P
        ==> ?r x. r IN ring_carrier k /\ x IN ring_carrier k /\
                  ~(r = Cx(&0)) /\ emb v r <= &1 /\
                  --(log(emb v r)) = beal_spectral_input_delta k s v /\
                  emb v x <= exp(--(beal_spectral_flag_c (beal_spectral_input_flag s v))) /\
                  pbeal_cnorm (emb v) (beal_jets_prism_d P x) <=
                  exp(--(beal_spectral_flag_d (beal_spectral_input_flag s v))) /\
                  (!ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I)
                        ==> beal_jets_emb k (\x. x) ta (beal_jets_hot s v ta) =
                            r) /\
                  (!ta. ta IN group_carrier (galois_group (subfield_generated k {},k) I)
                        ==> beal_jets_emb k (\x. x) ta (beal_jets_cold s v ta) =
                            r * x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_INPUT_X_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST(beal_spectral_input_x s) IN ring_carrier k /\
    SND(beal_spectral_input_x s) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SPECTRAL_FIELD_INT_CLOSED];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_SPECTRAL_INPUT_FITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`beal_spectral_flag_pivot (beal_spectral_input_flag s v)
       (beal_spectral_input_x s)`;
    `beal_spectral_flag_slope (beal_spectral_input_flag s v)
       (beal_spectral_input_x s)`] THEN
  MP_TAC(SPECL [`k:complex ring`; `beal_spectral_input_flag s v`;
                `beal_spectral_input_x s`] BEAL_SPECTRAL_FLAG_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:complex ring`; `beal_spectral_input_flag s v`;
                `beal_spectral_input_x s`] BEAL_SPECTRAL_FLAG_INT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(beal_spectral_flag_pivot (beal_spectral_input_flag s v)
        (beal_spectral_input_x s) = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_spectral_flag_fits];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:complex ring`; `emb:(complex->bool)->complex->real`;
                `v:complex->bool`;
                `beal_spectral_flag_pivot (beal_spectral_input_flag s v)
                   (beal_spectral_input_x s)`]
    BEAL_SPECTRAL_PLACE_EMB_NORM) THEN
  MP_TAC(SPECL [`k:complex ring`; `emb:(complex->bool)->complex->real`;
                `v:complex->bool`;
                `beal_spectral_flag_slope (beal_spectral_input_flag s v)
                   (beal_spectral_input_x s)`]
    BEAL_SPECTRAL_PLACE_EMB_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SPECTRAL_ABV_CLAUSES];
    MP_TAC(SPEC_ALL BEAL_SPECTRAL_INPUT_LOG_PIVOT) THEN
    ASM_REWRITE_TAC[BEAL_SPECTRAL_INPUT_COE_PIVOT];
    ASM_SIMP_TAC[BEAL_SPECTRAL_FLAG_FITS_ABV_SLOPE];
    MP_TAC(ISPECL
     [`k:complex ring`; `emb:(complex->bool)->complex->real`;
      `beal_spectral_input_flag s v`; `v:complex->bool`;
      `beal_spectral_input_x s`; `beal_jets_prism_d (P:beal_prism_cx)`]
     BEAL_SPECTRAL_FLAG_FITS_DER_SLOPE_CP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC BEAL_JETS_PRISM_D;
      MATCH_MP_TAC BEAL_JETS_PRISM_D_ADD;
      MATCH_MP_TAC BEAL_JETS_PRISM_D_MUL] THEN
    MAP_EVERY EXISTS_TAC
     [`k:complex ring`; `tr_arith_fin_place_res_prime (k:complex ring) v`] THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[beal_jets_hot; BEAL_SPECTRAL_INPUT_SLOT_EQ; BEAL_JB_CLEAR_EMB_FLAG];
    ASM_SMT_TAC[beal_jets_cold; BEAL_SPECTRAL_INPUT_SLOT_EQ; BEAL_JB_CLEAR_EMB_FLAG;
      beal_spectral_flag_slope; COMPLEX_DIV_LMUL]]);;

let BEAL_JETS_CLEARING_AT_LEAST = prove
 (`!(k:K ring) p av (P:beal_prism) t (m:num) sg c.
        beal_jets_prism k p av P /\ beal_jets_prism_is_teich P t /\
        sg IN complex_embeddings k /\
        pbeal_cnorm av (beal_jets_prism_ev P (m,sg) t) <= exp(--c)
        ==> beal_jets_prism_at_least k p av P t (c / beal_jets_factor p m)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[beal_jets_prism_at_least] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num#(K->complex)` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  SUBGOAL_THEN `(m:num,sg:K->complex) IN beal_jets_slot k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BEAL_JETS_SLOT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`; `t:R`;
    `i:num#(K->complex)`; `(m:num,sg:K->complex)`]
   BEAL_JETS_PRISM_TEICH_W) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_jets_prism_w; beal_jets_factor] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_POW_LT] THEN
  SUBGOAL_THEN `t IN ring_carrier (beal_jets_prism_ring (P:beal_prism))`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_JETS_PRISM_IS_TEICH]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`;
    `(m:num,sg:K->complex)`; `t:R`] BEAL_JETS_PRISM_EV_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `p:num`; `av:complex->real`; `P:beal_prism`; `t:R`;
    `(m:num,sg:K->complex)`] BEAL_JETS_PRISM_TEICH_NE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `av:complex->real`] PBEAL_M4_CP_NORM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < pbeal_cnorm av (beal_jets_prism_ev (P:beal_prism) (m,sg) t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < x`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[lib_rlog; REAL_ARITH `&0 < x ==> abs x = x`] THEN
  MP_TAC(SPECL
   [`pbeal_cnorm av (beal_jets_prism_ev (P:beal_prism) (m,sg) t)`;
    `exp(--c)`] LOG_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[LOG_EXP] THEN REAL_ARITH_TAC);;

let BEAL_JB_CLEAR_RING_ALPHA = prove
 (`!(r:A ring) z h a.
        z IN ring_carrier r /\ h IN ring_carrier r /\ a IN ring_carrier r
        ==> ring_sub r (ring_mul r (ring_pow r z 2) h) (ring_mul r a z) =
            ring_mul r z (ring_sub r (ring_mul r z h) a)`,
  RING_TAC);;

let BEAL_JB_CLEAR_RING_BETA = prove
 (`!(r:A ring) z h c a t.
        z IN ring_carrier r /\ h IN ring_carrier r /\ c IN ring_carrier r /\
        a IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_sub r (ring_mul r (ring_pow r z 2) c) (ring_mul r a t) =
            ring_add r
              (ring_mul r z (ring_sub r (ring_mul r z c) (ring_mul r h t)))
              (ring_mul r (ring_sub r (ring_mul r z h) a) t)`,
  RING_TAC);;

let BEAL_JB_CLEAR_SMALL_ELEMENT = prove
 (`!p f e. prime p /\ pbeal_pabs p f /\ &0 < e
           ==> ?y. y IN ring_carrier (pbeal_cp f) /\
                   &0 < pbeal_cnorm f y /\ pbeal_cnorm f y < e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 < &p` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`inv(&p)`; `e:real`] REAL_ARCH_POW_INV) THEN
  ASM_SIMP_TAC[REAL_INV_LT_1] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  EXISTS_TAC `ring_pow (pbeal_cp f) (ring_of_num (pbeal_cp f) p) n` THEN
  ASM_SMT_TAC[PBEAL_M4_CP_NORM_P_POW; RING_POW; RING_OF_NUM; REAL_INV_POW; REAL_POW_LT;
    REAL_LT_INV]);;

let BEAL_JB_CLEAR_EV = prove
 (`!(k:K ring) p f (P:beal_prism) (m:num) sg y u w.
        beal_jets_prism k p f P /\ sg IN complex_embeddings k /\
        y IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f y <= &1 /\
        u IN ring_carrier (pbeal_cp f) /\ pbeal_cnorm f u <= &1 /\
        w IN ring_carrier (pbeal_cp f)
        ==> beal_jets_prism_ev P (m,sg)
              (ring_mul (beal_jets_prism_ring P)
                 (beal_jets_prism_teich P m y) (beal_jets_prism_teich P m u)) =
            ring_mul (pbeal_cp f) y u /\
            beal_jets_prism_ev P (m,sg)
              (ring_add (beal_jets_prism_ring P)
                 (ring_mul (beal_jets_prism_ring P)
                    (beal_jets_prism_teich P m y)
                    (beal_jets_prism_teich P m u))
                 (ring_mul (beal_jets_prism_ring P)
                    (beal_jets_prism_xi P m) (beal_jets_prism_teich P m w))) =
            ring_mul (pbeal_cp f) y u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(m:num,sg:K->complex) IN beal_jets_slot k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BEAL_JETS_SLOT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`;
    `(m:num,sg:K->complex)`] BEAL_JETS_PRISM_EV) THEN
  ASM_SMT_TAC[BEAL_JETS_PRISM_TEICH; BEAL_JETS_PRISM_XI; BEAL_JETS_PRISM_EV_TEICH;
    BEAL_JETS_PRISM_KER; BEAL_JETS_PRISM_ETA_DVD_XI; FST; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_ADD; RING_MUL; BEAL_JETS_PRISM_EV_IN; RING_MUL_LZERO; RING_ADD_RZERO]);;

let BEAL_JB_CLEAR_CONSTRUCT = prove
 (`!(k:K ring) p f (P:beal_prism) (m:num) (G:A->bool) (br:A->K->complex)
    (hot:A->K) (cold:A->K) r x c d dl.
        beal_jets_prism k p f P /\
        (!ta. ta IN G
              ==> br ta IN complex_embeddings k /\
                  hot ta IN ring_carrier (ring_of_integers k) /\
                  cold ta IN ring_carrier (ring_of_integers k) /\
                  br ta (hot ta) = r /\ br ta (cold ta) = r * x) /\
        r IN ring_carrier algebraic_numbers /\
        x IN ring_carrier algebraic_numbers /\
        ~(r = Cx(&0)) /\ f r <= &1 /\ --(log(f r)) = dl /\
        &0 <= c /\ f x <= exp(--c) /\
        pbeal_cnorm f (beal_jets_prism_d P x) <= exp(--d)
        ==> ?zz a z t0 t1.
              &0 <= zz /\ &0 <= zz + d /\
              a IN ring_carrier (beal_jets_prism_ring P) /\
              (!sg. sg IN complex_embeddings k
                    ==> ~(beal_jets_prism_ev P (m,sg) a = ring_0 (pbeal_cp f))) /\
              (!sg. sg IN complex_embeddings k
                    ==> beal_jets_prism_w p f P (m,sg) a =
                        (zz + dl) / beal_jets_factor p m) /\
              beal_jets_prism_is_teich P z /\
              ~(z = ring_0 (beal_jets_prism_ring P)) /\
              (!i. i IN beal_jets_slot k
                   ==> beal_jets_prism_w p f P i z = zz / beal_jets_factor p m) /\
              beal_jets_prism_at_least k p f P t0 ((zz + c) / beal_jets_factor p m) /\
              beal_jets_prism_at_least k p f P t1 ((zz + d) / beal_jets_factor p m) /\
              (!ta. ta IN G
                    ==> ring_divides (beal_jets_prism_ring P)
                          (ring_pow (beal_jets_prism_ring P)
                             (beal_jets_prism_eta P (m,br ta)) 2)
                          (ring_sub (beal_jets_prism_ring P)
                             (ring_mul (beal_jets_prism_ring P)
                                (ring_pow (beal_jets_prism_ring P) z 2)
                                (beal_jets_prism_of P (hot ta)))
                             (ring_mul (beal_jets_prism_ring P) a z))) /\
              (!ta. ta IN G
                    ==> ring_divides (beal_jets_prism_ring P)
                          (ring_pow (beal_jets_prism_ring P)
                             (beal_jets_prism_eta P (m,br ta)) 2)
                          (ring_sub (beal_jets_prism_ring P)
                             (ring_mul (beal_jets_prism_ring P)
                                (ring_pow (beal_jets_prism_ring P) z 2)
                                (beal_jets_prism_of P (cold ta)))
                             (ring_mul (beal_jets_prism_ring P) a
                                (ring_add (beal_jets_prism_ring P) t0
                                   (ring_mul (beal_jets_prism_ring P)
                                      (beal_jets_prism_xi P m) t1)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "G") STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_BASICS) THEN
  MP_TAC(SPEC_ALL PBEAL_M4_CP_NORM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `f (x:complex) <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `exp(--c)` THEN ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < f (r:complex)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M3_PABS_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `pbeal_cemb f r IN ring_carrier (pbeal_cp f) /\
    pbeal_cemb f x IN ring_carrier (pbeal_cp f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PBEAL_M4_CP_CEMB_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_prism_d (P:beal_prism) r IN ring_carrier (pbeal_cp f) /\
    beal_jets_prism_d (P:beal_prism) x IN ring_carrier (pbeal_cp f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_PRISM_D]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_JETS_PRISM_OF) THEN
  SUBGOAL_THEN
   `beal_jets_prism_of (P:beal_prism) (ring_1 (ring_of_integers (k:K ring))) =
    ring_1 (beal_jets_prism_ring P)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1); ALL_TAC] THEN
  SUBGOAL_THEN
   `!ta:A. ta IN G
           ==> beal_jets_prism_of (P:beal_prism) (hot ta) IN
               ring_carrier (beal_jets_prism_ring P) /\
               beal_jets_prism_of (P:beal_prism) (cold ta) IN
               ring_carrier (beal_jets_prism_ring P)`
  (LABEL_TAC "OFG") THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ta:A. ta IN G
           ==> (br:A->K->complex) ta (ring_1 (ring_of_integers k)) = Cx(&1)`
  (LABEL_TAC "ONE") THENL
   [X_GEN_TAC `ta:A` THEN DISCH_TAC THEN
    USE_THEN "G" (MP_TAC o SPEC `ta:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o CONJUNCT1) THEN
    REWRITE_TAC[RING_OF_INTEGERS; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC `dr = beal_jets_prism_d (P:beal_prism) r` THEN
  ABBREV_TAC `dx = beal_jets_prism_d (P:beal_prism) x` THEN
  SUBGOAL_THEN `&0 <= pbeal_cnorm f dr` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`p:num`; `f:complex->real`;
    `min (exp d) (inv(&1 + pbeal_cnorm f dr))`]
   BEAL_JB_CLEAR_SMALL_ELEMENT) THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_EXP_POS_LT] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:cp` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `pbeal_cnorm f y * (&1 + pbeal_cnorm f dr) < &1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= pbeal_cnorm f y * pbeal_cnorm f dr` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `pbeal_cnorm f y <= &1 /\ pbeal_cnorm f y * pbeal_cnorm f dr <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= --(log(pbeal_cnorm f y)) /\
    exp(--(--(log(pbeal_cnorm f y)))) = pbeal_cnorm f y /\
    &0 <= --(log(pbeal_cnorm f y)) + d`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_NEG_NEG; EXP_LOG] THEN
    MP_TAC(SPECL [`pbeal_cnorm f y`; `&1`] LOG_MONO_LE_IMP) THEN
    MP_TAC(SPECL [`pbeal_cnorm f y`; `exp d`] LOG_MONO_LE_IMP) THEN
    ASM_SIMP_TAC[LOG_1; LOG_EXP; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `zz = --(log(pbeal_cnorm f y))` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `pbeal_cnorm f y * pbeal_cnorm f dx <= exp(--(zz + d)) /\
    pbeal_cnorm f y * f (x:complex) <= exp(--(zz + c))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_NEG_ADD; REAL_EXP_ADD] THEN ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `pbeal_cnorm f y * pbeal_cnorm f dx <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(--(zz + d))` THEN
    ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (pbeal_cp f) y dr IN ring_carrier (pbeal_cp f) /\
    ring_mul (pbeal_cp f) y dx IN ring_carrier (pbeal_cp f)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(y = ring_0 (pbeal_cp f))` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul (pbeal_cp f) y (pbeal_cemb f r) = ring_0 (pbeal_cp f))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; PBEAL_M4_CP_CEMB_EQ_0];
    ALL_TAC] THEN
  (* typing in the ring of the prism, Teichmuller elements *)
  SUBGOAL_THEN
   `beal_jets_prism_teich (P:beal_prism) m y IN
    ring_carrier (beal_jets_prism_ring P) /\
    beal_jets_prism_teich (P:beal_prism) m (pbeal_cemb f r) IN
    ring_carrier (beal_jets_prism_ring P) /\
    beal_jets_prism_teich (P:beal_prism) m (pbeal_cemb f x) IN
    ring_carrier (beal_jets_prism_ring P) /\
    beal_jets_prism_teich (P:beal_prism) m (ring_mul (pbeal_cp f) y dr) IN
    ring_carrier (beal_jets_prism_ring P) /\
    beal_jets_prism_teich (P:beal_prism) m (ring_mul (pbeal_cp f) y dx) IN
    ring_carrier (beal_jets_prism_ring P) /\
    beal_jets_prism_xi (P:beal_prism) m IN
    ring_carrier (beal_jets_prism_ring P)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_PRISM_TEICH; BEAL_JETS_PRISM_XI]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_prism_is_teich (P:beal_prism) (beal_jets_prism_teich P m y) /\
    beal_jets_prism_is_teich (P:beal_prism)
      (beal_jets_prism_teich P m (pbeal_cemb f x)) /\
    beal_jets_prism_is_teich (P:beal_prism)
      (beal_jets_prism_teich P m (ring_mul (pbeal_cp f) y dx))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_PRISM_IS_TEICH_TEICH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_jets_prism_is_teich (P:beal_prism)
      (ring_mul (beal_jets_prism_ring P) (beal_jets_prism_teich P m y)
         (beal_jets_prism_teich P m (pbeal_cemb f x)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_PRISM_TEICH_MUL]; ALL_TAC] THEN
  (* the evaluations *)
  SUBGOAL_THEN
   `(!sg. sg IN complex_embeddings (k:K ring)
          ==> beal_jets_prism_ev (P:beal_prism) (m,sg)
                (beal_jets_prism_teich P m y) = y) /\
    (!sg. sg IN complex_embeddings (k:K ring)
          ==> beal_jets_prism_ev (P:beal_prism) (m,sg)
                (beal_jets_prism_teich P m (ring_mul (pbeal_cp f) y dx)) =
              ring_mul (pbeal_cp f) y dx)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BEAL_JETS_PRISM_EV_TEICH THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `p:num`; `f:complex->real`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!sg. sg IN complex_embeddings (k:K ring)
          ==> beal_jets_prism_ev (P:beal_prism) (m,sg)
                (ring_add (beal_jets_prism_ring P)
                   (ring_mul (beal_jets_prism_ring P)
                      (beal_jets_prism_teich P m y)
                      (beal_jets_prism_teich P m (pbeal_cemb f r)))
                   (ring_mul (beal_jets_prism_ring P)
                      (beal_jets_prism_xi P m)
                      (beal_jets_prism_teich P m
                         (ring_mul (pbeal_cp f) y dr)))) =
              ring_mul (pbeal_cp f) y (pbeal_cemb f r)) /\
    (!sg. sg IN complex_embeddings (k:K ring)
          ==> beal_jets_prism_ev (P:beal_prism) (m,sg)
                (ring_mul (beal_jets_prism_ring P)
                   (beal_jets_prism_teich P m y)
                   (beal_jets_prism_teich P m (pbeal_cemb f x))) =
              ring_mul (pbeal_cp f) y (pbeal_cemb f x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL
       [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`; `m:num`;
        `sg:K->complex`; `y:cp`; `pbeal_cemb f r`;
        `ring_mul (pbeal_cp f) y dr`] BEAL_JB_CLEAR_EV);
      MP_TAC(ISPECL
       [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`; `m:num`;
        `sg:K->complex`; `y:cp`; `pbeal_cemb f x`; `y:cp`]
       BEAL_JB_CLEAR_EV)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (beal_jets_prism_ring (P:beal_prism))
      (ring_mul (beal_jets_prism_ring P)
         (beal_jets_prism_teich P m y)
         (beal_jets_prism_teich P m (pbeal_cemb f r)))
      (ring_mul (beal_jets_prism_ring P)
         (beal_jets_prism_xi P m)
         (beal_jets_prism_teich P m (ring_mul (pbeal_cp f) y dr))) IN
    ring_carrier (beal_jets_prism_ring P) /\
    ring_mul (beal_jets_prism_ring (P:beal_prism))
      (beal_jets_prism_teich P m y)
      (beal_jets_prism_teich P m (pbeal_cemb f x)) IN
    ring_carrier (beal_jets_prism_ring P)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `sg0:K->complex` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN
   `~(beal_jets_prism_teich (P:beal_prism) m y =
      ring_0 (beal_jets_prism_ring P))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `sg0:K->complex` o check
     (fun th -> is_forall(concl th) &&
                is_var(rand(snd(dest_imp(snd(dest_forall(concl th)))))))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`;
      `(m:num,sg0:K->complex)`] BEAL_JETS_PRISM_EV) THEN
    ASM_SMT_TAC[BEAL_JETS_SLOT; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  ABBREV_TAC `z = beal_jets_prism_teich (P:beal_prism) m y` THEN
  ABBREV_TAC
   `t1 = beal_jets_prism_teich (P:beal_prism) m (ring_mul (pbeal_cp f) y dx)` THEN
  ABBREV_TAC
   `a = ring_add (beal_jets_prism_ring (P:beal_prism))
          (ring_mul (beal_jets_prism_ring P) z
             (beal_jets_prism_teich P m (pbeal_cemb f r)))
          (ring_mul (beal_jets_prism_ring P)
             (beal_jets_prism_xi P m)
             (beal_jets_prism_teich P m (ring_mul (pbeal_cp f) y dr)))` THEN
  ABBREV_TAC
   `t0 = ring_mul (beal_jets_prism_ring (P:beal_prism)) z
           (beal_jets_prism_teich P m (pbeal_cemb f x))` THEN
  MAP_EVERY EXISTS_TAC [`zz:real`; `a:R`; `z:R`; `t0:R`; `t1:R`] THEN
  ASM_REWRITE_TAC[] THEN
  (* the divisibility common to alpha and beta *)
  SUBGOAL_THEN
   `!ta:A. ta IN G
           ==> ring_divides (beal_jets_prism_ring (P:beal_prism))
                 (ring_pow (beal_jets_prism_ring P)
                    (beal_jets_prism_eta P (m,(br:A->K->complex) ta)) 2)
                 (ring_sub (beal_jets_prism_ring P)
                    (ring_mul (beal_jets_prism_ring P) z
                       (beal_jets_prism_of P ((hot:A->K) ta)))
                    a)`
  (LABEL_TAC "DV") THENL
   [X_GEN_TAC `ta:A` THEN DISCH_TAC THEN
    USE_THEN "G" (MP_TAC o SPEC `ta:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`;
      `(m:num,(br:A->K->complex) ta)`;
      `ring_1 (ring_of_integers (k:K ring))`; `(hot:A->K) ta`;
      `r:complex`; `y:cp`] BEAL_JETS_PRISM_CLEAR) THEN
    ASM_SIMP_TAC[BEAL_JETS_SLOT; RING_1; COMPLEX_MUL_LID;
                 RING_MUL_LID];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[beal_jets_prism_w; beal_jets_factor] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[REAL_LT_MUL; lib_rlog; LOG_MUL; REAL_NEG_ADD];
    X_GEN_TAC `i:num#(K->complex)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`; `z:R`;
      `i:num#(K->complex)`; `(m:num,sg0:K->complex)`]
     BEAL_JETS_PRISM_TEICH_W) THEN
    ASM_REWRITE_TAC[BEAL_JETS_SLOT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[beal_jets_prism_w; beal_jets_factor] THEN
    ASM_SIMP_TAC[lib_rlog; REAL_ARITH `&0 < x ==> abs x = x`];
    MATCH_MP_TAC BEAL_JETS_CLEARING_AT_LEAST THEN
    EXISTS_TAC `sg0:K->complex` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC BEAL_JETS_CLEARING_AT_LEAST THEN
    EXISTS_TAC `sg0:K->complex` THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[BEAL_JB_CLEAR_RING_ALPHA; RING_DIVIDES_LMUL];
    X_GEN_TAC `ta:A` THEN DISCH_TAC THEN
    USE_THEN "G" (MP_TAC o SPEC `ta:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `p:num`; `f:complex->real`; `P:beal_prism`;
      `(m:num,(br:A->K->complex) ta)`; `(hot:A->K) ta`; `(cold:A->K) ta`;
      `x:complex`; `y:cp`] BEAL_JETS_PRISM_CLEAR) THEN
    ASM_SIMP_TAC[BEAL_JETS_SLOT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`beal_jets_prism_ring (P:beal_prism)`; `z:R`;
      `beal_jets_prism_of (P:beal_prism) ((hot:A->K) ta)`;
      `beal_jets_prism_of (P:beal_prism) ((cold:A->K) ta)`; `a:R`;
      `ring_add (beal_jets_prism_ring (P:beal_prism)) t0
         (ring_mul (beal_jets_prism_ring P) (beal_jets_prism_xi P m) t1)`]
     BEAL_JB_CLEAR_RING_BETA) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_SMT_TAC[RING_DIVIDES_LMUL; RING_DIVIDES_RMUL; RING_ADD;
      RING_MUL]]);;

let BEAL_JETS_CLEARING_EXISTS_CLEARING = prove
 (`!k emb s v (P:beal_prism_cx)
    (m:num).
        beal_spectral_field k /\ beal_spectral_place_emb k emb /\
        beal_spectral_input k emb s /\ v IN tr_arith_fin_place k /\
        beal_jets_prism k (tr_arith_fin_place_res_prime k v) (emb v) P
        ==> ?cl. beal_jets_clearing k emb s v P m cl`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_JETS_CLEARING_ROW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:complex`
   (X_CHOOSE_THEN `x:complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `beal_place_abs_emb k v (\x:complex. x)
      ((emb:(complex->bool)->complex->real) v)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PLACE_ABS_EMB_ID; beal_spectral_field; beal_spectral_place_emb];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:complex ring`; `tr_arith_fin_place_res_prime (k:complex ring) v`;
    `(emb:(complex->bool)->complex->real) v`; `P:beal_prism_cx`; `m:num`;
    `group_carrier (galois_group (subfield_generated (k:complex ring) {},k) I)`;
    `beal_jets_emb (k:complex ring) (\x. x)`;
    `beal_jets_hot s v`; `beal_jets_cold s v`; `r:complex`; `x:complex`;
    `beal_spectral_flag_c (beal_spectral_input_flag s v)`;
    `beal_spectral_flag_d (beal_spectral_input_flag s v)`;
    `beal_spectral_input_delta k s v`] BEAL_JB_CLEAR_CONSTRUCT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SPECTRAL_FLAG_C_NONNEG; BEAL_JETS_EMB; BEAL_JETS_HOT; BEAL_JETS_COLD;
     BEAL_SPECTRAL_FIELD_ALGEBRAIC];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`zz:real`; `a:R`; `z:R`; `t0:R`; `t1:R`] THEN
  STRIP_TAC THEN
  EXISTS_TAC `(zz:real,a:R,z:R,t0:R,t1:R)` THEN
  ASM_REWRITE_TAC[beal_jets_clearing; BEAL_JETS_CLEARING_CLAUSES;
                  beal_jets_branch]);;

type_invention_error := false;;
