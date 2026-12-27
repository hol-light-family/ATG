(* ========================================================================= *)
(* Coordinates and weights on the normal-form space (paper, section 6). A    *)
(* slot is a Witt-vector coordinate idx on the entry of a root, limited by   *)
(* the step of the root (idx < step). The small weight p^idx measures orders *)
(* of jets, the Carnot weight step p^idx measures degrees.                   *)
(* abc_decoder_ambient p s q is the monomial basis of the space dual to the  *)
(* decoder's ambient space, abc_decoder_aperture p s q a the indices for low *)
(* jets and monomial test functionals.                                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The slots are the set abc_decoder_slot s of pairs v = (rt,idx) :        *)
(*   (num#num)#num with rt a root (ABC/abc_decoder_group_defs.ml) and idx    *)
(*   below the step of rt (so idx < s); the root of v is FST v, its          *)
(*   coordinate is SND v, and equality of slots is pair equality. The set is *)
(*   finite: FINITE_ABC_DECODER_SLOT.                                        *)
(* - The central slot j is abc_decoder_slot_central s j =                    *)
(*   (abc_decoder_root_top s,j).                                             *)
(* - abc_decoder_small_wt p and abc_decoder_carnot p are real functions on   *)
(*   (num#num)#num (defined for every pair; only their values on slots       *)
(*   matter).                                                                *)
(* - Exponent vectors on the slots are functions m:(num#num)#num->num with   *)
(*   monomial_vars m SUBSET abc_decoder_slot s (finite support follows).     *)
(*   abc_decoder_ambient p s q and abc_decoder_aperture p s q a are sets of  *)
(*   such vectors; the weight of an exponent vector is abc_witt_weight       *)
(*   (ABC/abc_witt_weight.ml).                                               *)
(* - Polynomials in the slot variables are, following the convention of      *)
(*   ABC/abc_witt_defs.ml, polynomials over the whole type (num#num)#num,    *)
(*   poly_ring r (:(num#num)#num); statements about them restrict exponent   *)
(*   vectors and variables to the slots.                                     *)
(* Priority: real (weights).                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_group_defs.ml";;
needs "ABC/abc_witt_weight.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Slots.                                                                    *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_slot = new_definition
 `abc_decoder_slot (s:num) =
        {v:(num#num)#num | FST v IN abc_decoder_root s /\
                           SND v < abc_decoder_root_step (FST v)}`;;

let IN_ABC_DECODER_SLOT = prove
 (`!s (rt:num#num) (j:num).
        (rt,j) IN abc_decoder_slot s <=>
        rt IN abc_decoder_root s /\ j < abc_decoder_root_step rt`,
  REWRITE_TAC[abc_decoder_slot; IN_ELIM_THM]);;

let FINITE_ABC_DECODER_SLOT = prove
 (`!s. FINITE (abc_decoder_slot s)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `abc_decoder_root s CROSS {j:num | j <= s}` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_ABC_DECODER_ROOT; FINITE_NUMSEG_LE] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ABC_DECODER_SLOT;
              IN_ELIM_THM] THEN
  ASM_SMT_TAC[IN_ABC_DECODER_ROOT; abc_decoder_root_step]);;

let abc_decoder_slot_central = new_definition
 `abc_decoder_slot_central (s:num) (j:num) = (abc_decoder_root_top s,j)`;;

let ABC_DECODER_SLOT_CENTRAL_IN = prove
 (`!s j. j < s ==> abc_decoder_slot_central s j IN abc_decoder_slot s`,
  ASM_SMT_TAC[abc_decoder_slot_central; IN_ABC_DECODER_SLOT;
    abc_decoder_root_top; abc_decoder_root_step; IN_ABC_DECODER_ROOT]);;

(* ------------------------------------------------------------------------- *)
(* Weights.                                                                  *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_small_wt = new_definition
 `abc_decoder_small_wt (p:num) (v:(num#num)#num) = &p pow (SND v)`;;

let abc_decoder_carnot = new_definition
 `abc_decoder_carnot (p:num) (v:(num#num)#num) =
        &(abc_decoder_root_step (FST v)) * abc_decoder_small_wt p v`;;

(* ------------------------------------------------------------------------- *)
(* The ambient monomials and the aperture.                                   *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_ambient = new_definition
 `abc_decoder_ambient (p:num) (s:num) (q:num) =
        {m:(num#num)#num->num |
           monomial_vars m SUBSET abc_decoder_slot s /\
           abc_witt_weight (abc_decoder_carnot p) m <=
           &4 * &s pow 2 * &q * &p pow (s - 1)}`;;

let abc_decoder_aperture = new_definition
 `abc_decoder_aperture (p:num) (s:num) (q:num) (a:real) =
        {m:(num#num)#num->num |
           monomial_vars m SUBSET abc_decoder_slot s /\
           abc_witt_weight (abc_decoder_small_wt p) m <=
           a * &q * &p pow (s - 1)}`;;
