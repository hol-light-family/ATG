(* ========================================================================= *)
(* Support file of the sector tap files: the representative of a residue     *)
(* class given by its code. The representative of a residue class modulo n   *)
(* is the integer of the field with coordinates in [0,n) in an integral      *)
(* basis that represents the class. The residue ring on codes,               *)
(* beal_stap_mod_ring k n of Beal/beal_sector_tap_support_mod_o.ml, has      *)
(* elements of type idx, and Beal/beal_residue.ml has the representative on  *)
(* the cosets (type K->bool). This file provides the representative on the   *)
(* codes, once, for all files that use it.                                   *)
(*                                                                           *)
(*   beal_stap_mod_rep k d w n y : K   the representative of the class with  *)
(*                                     code y (y:idx an element of           *)
(*                                     ring_carrier (beal_stap_mod_ring      *)
(*                                     k n); the integral basis is (d,w))    *)
(*   BEAL_STAP_MOD_REP_CLASS           the unfolding                         *)
(*   BEAL_STAP_MOD_REP                 the representative is an integer      *)
(*   BEAL_STAP_MOD_MAP_REP             the code of the class of the          *)
(*                                     representative of y is y              *)
(*   BEAL_STAP_MOD_REP_BOUND           its coordinates lie in [0,n)          *)
(*                                                                           *)
(* Encoding. beal_stap_mod_rep k d w n y is beal_residue_mod_o_rep k d w n   *)
(* of the coset whose code is y (chosen by @: for y in the carrier of the    *)
(* ring on codes the coset exists and is unique, because the code is a       *)
(* bijection: BEAL_STAP_MOD_REP_CLASS, which reduces every question about    *)
(* the constant to Beal/beal_residue.ml). The integral basis is the pair     *)
(* (d:num) (w:num->K) with free_basis (integer_ring,ring_of_integers k)      *)
(* (ring_of_int k) d w of Beal/beal_residue.ml; the argument order is that   *)
(* of beal_residue_mod_o_rep.                                                *)
(* Junk. For y outside the carrier of beal_stap_mod_ring k n, for n = 0 or   *)
(* k not a number field the value is unspecified: every statement has        *)
(* number_field k, ~(n = 0) and y in the carrier.                            *)
(* Inputs: Beal/beal_sector_tap_support_mod_o.ml (the ring on codes),        *)
(* Beal/beal_residue.ml (beal_residue_mod_o_rep; the proofs use its          *)
(* statements BEAL_RESIDUE_MOD_O_FINITE, _REP, _MOD_O_REP,                   *)
(* _REP_BOUND), Beal/beal_residue_norm.ml (not used by the proofs),          *)
(* Beal/beal_lib_ix.ml (beal_ix_code, BEAL_IX_CODE).                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_residue.ml";;
needs "Beal/beal_residue_norm.ml";;
needs "Beal/beal_lib_ix.ml";;
needs "Beal/beal_sector_tap_support_mod_o.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The representative of a coded residue class.                              *)
(* ------------------------------------------------------------------------- *)

(* The representative of the class with code y, in the basis (d,w) *)
let beal_stap_mod_rep = new_definition
 `beal_stap_mod_rep (k:K ring) (d:num) (w:num->K) (n:num) (y:idx) =
    beal_residue_mod_o_rep k d w n
      (@X. X IN ring_carrier (beal_residue_mod_o k n) /\
           beal_ix_code (ring_carrier (beal_residue_mod_o k n)) X = y)`;;

(* The unfolding: an element of the ring on codes is the code of a coset,    *)
(* and its representative is the representative of that coset                *)
let BEAL_STAP_MOD_REP_CLASS = prove
 (`!(k:K ring) (d:num) (w:num->K) (n:num) y.
        number_field k /\ ~(n = 0) /\
        y IN ring_carrier (beal_stap_mod_ring k n)
        ==> ?X. X IN ring_carrier (beal_residue_mod_o k n) /\
                beal_ix_code (ring_carrier (beal_residue_mod_o k n)) X = y /\
                beal_stap_mod_rep k d w n y =
                beal_residue_mod_o_rep k d w n X`,
  ASM_SMT_TAC[beal_stap_mod_rep; BEAL_IX_CODE; BEAL_RESIDUE_MOD_O_FINITE;
    BEAL_STAP_MOD_RING_CARRIER; IN_IMAGE]);;

(* The representative is an integer of the field *)
let BEAL_STAP_MOD_REP = prove
 (`!(k:K ring) (d:num) (w:num->K) (n:num) y.
        number_field k /\ ~(n = 0) /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w /\
        y IN ring_carrier (beal_stap_mod_ring k n)
        ==> beal_stap_mod_rep k d w n y IN
            ring_carrier (ring_of_integers k)`,
  ASM_SMT_TAC[BEAL_STAP_MOD_REP_CLASS; BEAL_RESIDUE_MOD_O_REP;
    NUMBER_FIELD_IMP_FIELD]);;

(* The code of the class of the representative of y is y *)
let BEAL_STAP_MOD_MAP_REP = prove
 (`!(k:K ring) (d:num) (w:num->K) (n:num) y.
        number_field k /\ ~(n = 0) /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w /\
        y IN ring_carrier (beal_stap_mod_ring k n)
        ==> beal_stap_mod_map k n (beal_stap_mod_rep k d w n y) = y`,
  ASM_SMT_TAC[BEAL_STAP_MOD_REP_CLASS; beal_stap_mod_map;
    BEAL_RESIDUE_MOD_O_MOD_O_REP; NUMBER_FIELD_IMP_FIELD]);;

(* The coordinates of the representative lie in [0,n) *)
let BEAL_STAP_MOD_REP_BOUND = prove
 (`!(k:K ring) (d:num) (w:num->K) (n:num) y (i:num).
        number_field k /\ ~(n = 0) /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w /\
        y IN ring_carrier (beal_stap_mod_ring k n) /\ i < d
        ==> &0 <= basis_coordinates (integer_ring,ring_of_integers k)
                    (ring_of_int k) d w (beal_stap_mod_rep k d w n y) i /\
            basis_coordinates (integer_ring,ring_of_integers k)
              (ring_of_int k) d w (beal_stap_mod_rep k d w n y) i < &n`,
  ASM_SMT_TAC[BEAL_STAP_MOD_REP_CLASS; BEAL_RESIDUE_MOD_O_REP_BOUND;
    NUMBER_FIELD_IMP_FIELD]);;

type_invention_error := false;;
