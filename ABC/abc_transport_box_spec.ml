(* ========================================================================= *)
(* Geometry of expansion (Section 7 of the abc paper), interface.            *)
(* abc_transport_box s L is the set of masks of the unitriangular group      *)
(* abc_decoder_g s integer_ring whose entry at each root rt lies in          *)
(* [0, ceil(exp(step(rt) L))). The facts used later are theorems of          *)
(* ABC/abc_transport_box_main.ml: the word length bound, the cardinality     *)
(* bound, the matches with a central and with a left translate, and the      *)
(* words reaching each mask of the larger box by elementary moves, with      *)
(* matching guarantees at all prefixes. This file has the boxes and the      *)
(* word length (abc_transport_word_length).                                  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The group is abc_decoder_g s integer_ring                               *)
(*   (ABC/abc_decoder_group_defs.ml), with the roots abc_decoder_root s,     *)
(*   the entries abc_decoder_entry g rt and the elements                     *)
(*   abc_decoder_simple integer_ring s i t and                               *)
(*   abc_decoder_central integer_ring s y.                                   *)
(* - abc_transport_box_width L rt is the least n with                        *)
(*   exp(step(rt) L) <= n, where step(rt) is abc_decoder_root_step rt.       *)
(* - A box is the set abc_transport_box s L of its masks. The list of the    *)
(*   masks of a box is the identity (\g. g) on the index set                 *)
(*   abc_transport_box s L, and the coordinate of g at rt is                 *)
(*   abc_decoder_entry g rt. ABC_TRANSPORT_BOX_EQUIV_COORD:                  *)
(*   abc_decoder_g_of_entry is a bijection from the coordinate functions,    *)
(*   the cartesian_product of the ranges over the roots, onto the box. A     *)
(*   box is finite (ABC_TRANSPORT_BOX_FINITE) and holds the identity         *)
(*   (ABC_TRANSPORT_BOX_ID); its masks are group elements                    *)
(*   (ABC_TRANSPORT_BOX_SUBSET).                                             *)
(* - No proposition packages the five facts named above. Each is a theorem   *)
(*   of ABC/abc_transport_box_main.ml (names and encoding in the head of     *)
(*   that file), cited directly where it is used.                            *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_decoder_group_defs.ml";;
needs "ABC/abc_transport_core.ml";;
needs "Tensor/lib_real_log.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Widths and boxes.                                                         *)
(* ------------------------------------------------------------------------- *)

let abc_transport_box_width = new_definition
 `abc_transport_box_width (L:real) (rt:num#num) =
        minimal n. exp(&(abc_decoder_root_step rt) * L) <= &n`;;

let abc_transport_box = new_definition
 `abc_transport_box (s:num) (L:real) =
        {g | g IN group_carrier(abc_decoder_g s integer_ring) /\
             !rt. rt IN abc_decoder_root s
                  ==> &0 <= abc_decoder_entry g rt /\
                      abc_decoder_entry g rt <
                      &(abc_transport_box_width L rt)}`;;

let ABC_TRANSPORT_BOX_EQUIV_COORD = prove
 (`!s L.
        BIJ (\c. abc_decoder_g_of_entry integer_ring s (\rt. &(c rt)))
            (cartesian_product (abc_decoder_root s)
               (\rt. {k | k < abc_transport_box_width L rt}))
            (abc_transport_box s L)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!c i j. i < j /\ j <= s
            ==> abc_decoder_g_of_entry integer_ring s (\rt. &(c rt)) i j =
                &(c(i,j))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[abc_decoder_g_of_entry] THEN
    ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_UNITRIANGULAR_OF_UPPER_APPLY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. abc_decoder_g_of_entry integer_ring s (\rt. &(c rt)) IN
        group_carrier(abc_decoder_g s integer_ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABC_DECODER_G_OF_ENTRY_IN; INTEGER_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN cartesian_product (abc_decoder_root s)
               (\rt. {k | k < abc_transport_box_width L rt})
        ==> abc_decoder_g_of_entry integer_ring s (\rt. &(c rt)) IN
            abc_transport_box s L`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_CARTESIAN_PRODUCT; abc_transport_box; IN_ELIM_THM] THEN
    ASM_SMT_TAC[IN_ABC_DECODER_ROOT; abc_decoder_entry];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[BIJ; INJ; SURJ] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c1:num#num->num`; `c2:num#num->num`] THEN
    STRIP_TAC THEN MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`abc_decoder_root s`;
      `\rt. {k | k < abc_transport_box_width L rt}`] THEN
    ASM_SMT_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT];
    ALL_TAC] THEN
  X_GEN_TAC `g:num->num->int` THEN
  REWRITE_TAC[abc_transport_box; IN_ELIM_THM] THEN STRIP_TAC THEN
  EXISTS_TAC `RESTRICTION (abc_decoder_root s)
                (\rt. num_of_int(abc_decoder_entry g rt))` THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC OAI_LINEAR_ALGEBRA_UNITRIANGULAR_EXT_LT THEN
  MAP_EVERY EXISTS_TAC [`integer_ring`; `s + 1`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abc_decoder_g;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_GROUP]) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j:num <= s` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ABC_DECODER_ROOT] THEN
  ASM_SIMP_TAC[IN_ABC_DECODER_ROOT; abc_decoder_entry; INT_OF_NUM_OF_INT]);;

let ABC_TRANSPORT_BOX_SUBSET = prove
 (`!s L. abc_transport_box s L SUBSET
         group_carrier(abc_decoder_g s integer_ring)`,
  SIMP_TAC[abc_transport_box; SUBSET; IN_ELIM_THM]);;

let ABC_ASSEMBLY_ASSEMBLE_BOX_IN = prove
 (`!s L (g:num->num->int).
        g IN abc_transport_box s L
        ==> g IN group_carrier(abc_decoder_g s integer_ring)`,
  MESON_TAC[ABC_TRANSPORT_BOX_SUBSET; SUBSET]);;

let ABC_TRANSPORT_BOX_FINITE = prove
 (`!s L. FINITE(abc_transport_box s L)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC_ALL ABC_TRANSPORT_BOX_EQUIV_COORD) THEN
  REWRITE_TAC[BIJ; SURJ] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\c. abc_decoder_g_of_entry integer_ring s (\rt. &(c rt)))
          (cartesian_product (abc_decoder_root s)
             (\rt. {k | k < abc_transport_box_width L rt}))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CARTESIAN_PRODUCT_FINITE;
      FINITE_ABC_DECODER_ROOT; FINITE_NUMSEG_LT];
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_MESON_TAC[]]);;

let ABC_TRANSPORT_BOX_WIDTH = prove
 (`!L rt. exp(&(abc_decoder_root_step rt) * L) <=
          &(abc_transport_box_width L rt) /\
          (!n. exp(&(abc_decoder_root_step rt) * L) <= &n
               ==> abc_transport_box_width L rt <= n) /\
          0 < abc_transport_box_width L rt`,
  ASM_SMT_TAC[REAL_ARCH_SIMPLE; MINIMAL; abc_transport_box_width;
    REAL_EXP_POS_LT]);;

let ABC_TRANSPORT_BOX_ID = prove
 (`!s L. group_id(abc_decoder_g s integer_ring) IN abc_transport_box s L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_transport_box; IN_ELIM_THM] THEN
  ASM_SMT_TAC[GROUP_ID; IN_ABC_DECODER_ROOT;
    abc_decoder_entry; abc_decoder_g;
    OAI_LINEAR_ALGEBRA_UNITRIANGULAR_ONE_APPLY_NE; INTEGER_RING;
      ABC_TRANSPORT_BOX_WIDTH]);;

(* ------------------------------------------------------------------------- *)
(* Word length.                                                              *)
(* ------------------------------------------------------------------------- *)

let abc_transport_word_length = new_definition
 `abc_transport_word_length (s:num) = (s + 1) EXP 2 * 8 EXP s`;;
