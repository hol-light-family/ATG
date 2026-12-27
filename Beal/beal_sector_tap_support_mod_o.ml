(* ========================================================================= *)
(* Support file of the sector taps: the residue ring on codes. The values    *)
(* of a residue tap lie in the ring of integers of a number field k modulo   *)
(* n. The probe calculus takes its groups as (idx)group and its values in    *)
(* idx, and Beal/beal_residue.ml has the residue ring as a ring of cosets    *)
(* (beal_residue_mod_o k n, of type (K->bool)ring). This file provides the   *)
(* copy of that ring on the index type idx, ONCE, so that all files that     *)
(* tap residues use the same group.                                          *)
(*                                                                           *)
(*   beal_stap_mod_ring k n : (idx)ring  the copy beal_ix_ring of            *)
(*                                       beal_residue_mod_o k n              *)
(*   ring_additive_group                 its additive group: the group of a  *)
(*     (beal_stap_mod_ring k n)          residue tap                         *)
(*   beal_stap_mod_map k n x : idx       the code of the coset of x; the map *)
(*                                       is additive                         *)
(*                                       (BEAL_STAP_MOD_MAP_ADDITIVE)        *)
(*                                                                           *)
(* Encoding. beal_stap_mod_ring k n = beal_ix_ring (beal_residue_mod_o k n)  *)
(* (Beal/beal_lib_ix.ml): a ring with carrier                                *)
(* ixnums (CARD ..) to which the code of the cosets,                         *)
(* beal_ix_code (ring_carrier (beal_residue_mod_o k n)), is a ring           *)
(* isomorphism; beal_stap_mod_map k n x is the code of the coset of x. THE   *)
(* GROUP OF A RESIDUE TAP IS ring_additive_group (beal_stap_mod_ring k n),   *)
(* never beal_ix_group (ring_additive_group (beal_residue_mod_o k n)): the   *)
(* two are isomorphic but not equal as HOL objects (both are chosen by @     *)
(* and unspecified outside the carrier), and a probe is a probe on ONE       *)
(* family of groups. The ring is there for the files that multiply residues  *)
(* (Beal/beal_jet_bounds_jet_laws.ml and others).                            *)
(* Junk. For n = 0, or k not a number field, the ring of cosets is infinite  *)
(* or unspecified and so is the copy: every statement has number_field k and *)
(* ~(n = 0). beal_stap_mod_map k n x for x outside the ring of integers is   *)
(* junk (possibly outside the carrier): the files that use it type their     *)
(* values. For x in the ring of integers it lies in the carrier              *)
(* (BEAL_STAP_MOD_MAP_IN), which is what the laws of beal_pc_probe_read,     *)
(* beal_pc_probe_pull and beal_pc_read_comap ask of a map at ALL indices.    *)
(* Theorems: the ring is finite (BEAL_STAP_MOD_RING_FINITE, _RING_CARRIER,   *)
(* _RING_CARD), the map is a ring homomorphism (BEAL_STAP_MOD_MAP,           *)
(* _MAP_ADDITIVE, _MAP_IN) and surjective (_MAP_SURJECTIVE), it vanishes     *)
(* exactly on the multiples of n (_MAP_EQ_ZERO; _MAP_SMUL_SELF is the form   *)
(* that the supply predicate beal_pc_world_has_tap_mod of                    *)
(* Beal/beal_sector_tap_definitions.ml asks), and the injectivity of the     *)
(* code (_MAP_EQ), which reduces every other question to                     *)
(* Beal/beal_residue.ml.                                                     *)
(* Inputs: Beal/beal_residue.ml (beal_residue_mod_o, beal_residue_mod_o_map; *)
(* the proofs use BEAL_RESIDUE_MOD_O_MAP, _SURJECTIVE, _EQ_ZERO and          *)
(* BEAL_RESIDUE_MOD_O_FINITE of that file), Beal/beal_lib_ix.ml              *)
(* (beal_ix_ring, beal_ix_code, BEAL_IX_RING, _RING_CARRIER, _CODE_INJ).     *)
(* Used in Beal/beal_sector_tap_definitions.ml (beal_pc_read_tap_mod) and in *)
(* every file with a residue tap.                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_residue.ml";;
needs "Beal/beal_lib_ix.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ring on codes and the reduction map into it.                          *)
(* ------------------------------------------------------------------------- *)

(* The residue ring as a finite ring carried by idx *)
let beal_stap_mod_ring = new_definition
 `beal_stap_mod_ring (k:K ring) (n:num) =
    beal_ix_ring (beal_residue_mod_o k n)`;;

(* The residue of x as an element of that ring *)
let beal_stap_mod_map = new_definition
 `beal_stap_mod_map (k:K ring) (n:num) (x:K) =
    beal_ix_code (ring_carrier (beal_residue_mod_o k n))
                 (beal_residue_mod_o_map k n x)`;;

(* The code of the cosets is a ring isomorphism onto the copy *)
let BEAL_STAP_MOD_RING = prove
 (`!(k:K ring) n.
        number_field k /\ ~(n = 0)
        ==> ring_isomorphism (beal_residue_mod_o k n,beal_stap_mod_ring k n)
              (beal_ix_code (ring_carrier (beal_residue_mod_o k n)))`,
  ASM_SMT_TAC[beal_stap_mod_ring; BEAL_IX_RING; BEAL_RESIDUE_MOD_O_FINITE]);;

let BEAL_STAP_MOD_RING_CARRIER = prove
 (`!(k:K ring) n.
        number_field k /\ ~(n = 0)
        ==> ring_carrier (beal_stap_mod_ring k n) =
            ixnums (CARD (ring_carrier (beal_residue_mod_o k n)))`,
  ASM_SMT_TAC[beal_stap_mod_ring; BEAL_IX_RING_CARRIER;
    BEAL_RESIDUE_MOD_O_FINITE]);;

let BEAL_STAP_MOD_RING_FINITE = prove
 (`!(k:K ring) n.
        number_field k /\ ~(n = 0)
        ==> FINITE (ring_carrier (beal_stap_mod_ring k n))`,
  SIMP_TAC[BEAL_STAP_MOD_RING_CARRIER; TR_BASIC_FINITE_IXNUMS]);;

(* The number of elements: BEAL_RESIDUE_MOD_O_CARD gives its value *)
let BEAL_STAP_MOD_RING_CARD = prove
 (`!(k:K ring) n.
        number_field k /\ ~(n = 0)
        ==> CARD (ring_carrier (beal_stap_mod_ring k n)) =
            CARD (ring_carrier (beal_residue_mod_o k n))`,
  SIMP_TAC[BEAL_STAP_MOD_RING_CARRIER; TR_BASIC_CARD_IXNUMS]);;

(* The map is a ring homomorphism on the ring of integers *)
let BEAL_STAP_MOD_MAP = prove
 (`!(k:K ring) n.
        number_field k /\ ~(n = 0)
        ==> ring_homomorphism (ring_of_integers k,beal_stap_mod_ring k n)
                              (beal_stap_mod_map k n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_stap_mod_map (k:K ring) n =
    beal_ix_code (ring_carrier (beal_residue_mod_o k n)) o
    beal_residue_mod_o_map k n`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; beal_stap_mod_map]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; BEAL_RESIDUE_MOD_O_MAP;
    RING_ISOMORPHISM_IMP_HOMOMORPHISM; BEAL_STAP_MOD_RING]);;

(* The additive form, in which a residue map enters                          *)
(* beal_pc_world_has_tap_mod and beal_pc_probe_pull                          *)
let BEAL_STAP_MOD_MAP_ADDITIVE = prove
 (`!(k:K ring) n.
        number_field k /\ ~(n = 0)
        ==> group_homomorphism
              (ring_additive_group (ring_of_integers k),
               ring_additive_group (beal_stap_mod_ring k n))
              (beal_stap_mod_map k n)`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; BEAL_STAP_MOD_MAP]);;

(* The typing of the map *)
let BEAL_STAP_MOD_MAP_IN = prove
 (`!(k:K ring) n x.
        number_field k /\ ~(n = 0) /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_stap_mod_map k n x IN ring_carrier (beal_stap_mod_ring k n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_STAP_MOD_MAP) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let BEAL_STAP_MOD_MAP_SURJECTIVE = prove
 (`!(k:K ring) n y.
        number_field k /\ ~(n = 0) /\
        y IN ring_carrier (beal_stap_mod_ring k n)
        ==> ?x. x IN ring_carrier (ring_of_integers k) /\
                beal_stap_mod_map k n x = y`,
  ASM_SMT_TAC[BEAL_STAP_MOD_RING; RING_ISOMORPHISM; IN_IMAGE;
    BEAL_RESIDUE_MOD_O_SURJECTIVE; beal_stap_mod_map]);;

(* The code is injective on the cosets: two integers have the same coded     *)
(* residue iff they have the same residue                                    *)
let BEAL_STAP_MOD_MAP_EQ = prove
 (`!(k:K ring) n x y.
        number_field k /\ ~(n = 0) /\
        x IN ring_carrier (ring_of_integers k) /\
        y IN ring_carrier (ring_of_integers k)
        ==> (beal_stap_mod_map k n x = beal_stap_mod_map k n y <=>
             beal_residue_mod_o_map k n x = beal_residue_mod_o_map k n y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_stap_mod_map] THEN
  MATCH_MP_TAC BEAL_IX_CODE_INJ THEN
  ASM_SIMP_TAC[BEAL_RESIDUE_MOD_O_FINITE] THEN
  MP_TAC(SPEC_ALL BEAL_RESIDUE_MOD_O_MAP) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let BEAL_STAP_MOD_MAP_EQ_ZERO = prove
 (`!(k:K ring) n x.
        number_field k /\ ~(n = 0) /\
        x IN ring_carrier (ring_of_integers k)
        ==> (beal_stap_mod_map k n x = ring_0 (beal_stap_mod_ring k n) <=>
             ring_divides (ring_of_integers k) (ring_of_num k n) x)`,
  ASM_SMT_TAC[BEAL_RESIDUE_MOD_O_EQ_ZERO; BEAL_STAP_MOD_MAP; ring_homomorphism;
    BEAL_STAP_MOD_MAP_EQ; RING_0; BEAL_RESIDUE_MOD_O_MAP]);;

(* The map kills the multiples of n: for this map, the hypothesis on the     *)
(* homomorphism in the last conjunct of beal_pc_world_has_tap_mod            *)
let BEAL_STAP_MOD_MAP_SMUL_SELF = prove
 (`!(k:K ring) n x.
        number_field k /\ ~(n = 0) /\
        x IN ring_carrier (ring_of_integers k)
        ==> beal_stap_mod_map k n (ring_mul k (ring_of_num k n) x) =
            ring_0 (beal_stap_mod_ring k n)`,
  ASM_SMT_TAC[RING_OF_NUM; RING_OF_INTEGERS; RING_MUL;
    BEAL_STAP_MOD_MAP_EQ_ZERO; ring_divides]);;

type_invention_error := false;;
