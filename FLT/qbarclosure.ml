(* ========================================================================= *)
(* An algebraic closure of Q. qbar_setting k, this file's one constant, says *)
(* that k is an algebraically closed field of characteristic 0, Galois over  *)
(* its prime subfield k0 = subfield_generated k {}. For such a k, Galois     *)
(* over k0 is the same as algebraic over k0, since normality and             *)
(* separability are automatic in characteristic 0 (QBAR_SETTING_ALGEBRAIC):  *)
(* qbar_setting k says that k is an algebraic closure of Q.                  *)
(*                                                                           *)
(* Needs: Library/galois.ml (galois_extension; the algebraic closures of     *)
(* Library/fieldtheory.ml come with it).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

needs "Library/galois.ml";;

(* ------------------------------------------------------------------------- *)
(* The setting: an algebraically closed field of characteristic 0, Galois    *)
(* over its prime subfield (qbar_setting).                                   *)
(* ------------------------------------------------------------------------- *)

let qbar_setting = new_definition
 `qbar_setting (k:A ring) <=>
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I`;;

(* For an algebraically closed k of characteristic 0, Galois over the        *)
(* prime subfield k0 is algebraic over k0: GALOIS_IMP_ALGEBRAIC_EXTENSION    *)
(* one way; the other by ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION and       *)
(* SEPARABLE_EXTENSION_CHAR0, k0 having characteristic 0                     *)
(* (RING_CHAR_SUBFIELD_GENERATED).                                           *)

let QBAR_SETTING_ALGEBRAIC = prove
 (`!k:A ring.
        qbar_setting k <=>
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I`,
  ASM_SMT_TAC[qbar_setting; GALOIS_IMP_ALGEBRAIC_EXTENSION; galois_extension;
    ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION; SEPARABLE_EXTENSION_CHAR0;
    RING_CHAR_SUBFIELD_GENERATED]);;
