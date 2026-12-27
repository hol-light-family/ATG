(* ========================================================================= *)
(* The partition associated to a cut: for reading on the subsector J of I,   *)
(* the partition of I that consists of J and the (up to two) complementary   *)
(* pieces.                                                                   *)
(*                                                                           *)
(*   beal_cut_cell a b             the sector from a to b if a < b, no       *)
(*                                 sector otherwise                          *)
(*   beal_cut_parts c              the parts of the cut c: beal_cut_j c and  *)
(*                                 the two cells beside it in beal_cut_i c   *)
(*   BEAL_CUT_MEM_CELL             the elements of a cell                    *)
(*   BEAL_CUT_MEM_PARTS_IFF        the elements of the parts                 *)
(*   BEAL_CUT_MEM_PARTS            beal_cut_j c is one of the parts          *)
(*   BEAL_CUT_PARTITION_PARTS      the parts are a partition of beal_cut_i c *)
(*   BEAL_CUT_CELL_CARD_LE         a cell has at most one element            *)
(*   BEAL_CUT_CARD_PARTS_LE_THREE  there are at most three parts             *)
(*   BEAL_CUT_PARTS_SELF           if beal_cut_j c = beal_cut_i c, it is the *)
(*                                 only part                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The cells and the parts are sets of sectors, beal_sector->bool, as in   *)
(*   beal_cone_sector_partition (Beal/beal_probe_calculus_sector.ml); that   *)
(*   they are finite is a statement (BEAL_CUT_FINITE_CELL, _FINITE_PARTS).   *)
(*   The number of elements is CARD (of a finite set here).                  *)
(* - beal_cut_cell a b is {beal_cone_sector_mk a b} if a < b and {}          *)
(*   otherwise (beal_cone_sector_mk a b is meaningful for a < b).            *)
(* - The sector variable is sk; cuts are c.                                  *)
(* - A piece of a cut c is a sector sk with sk IN beal_cut_parts c; this     *)
(*   file gives no coding: a file that needs the at most three pieces as an  *)
(*   index set of codes codes them itself (beal_wp_mux_piece of              *)
(*   Beal/beal_sensor_power_sensors.ml).                                     *)
(* Inputs: Beal/beal_cut.ml (:beal_cut, beal_cut_i, beal_cut_j,              *)
(* BEAL_CUT_LE); Beal/beal_probe_calculus_sector.ml                          *)
(* (beal_cone_sector_partition, _apart) with Beal/beal_cone_sector.ml        *)
(* (:beal_sector, beal_cone_sector_lo, _hi, _mk and BEAL_CONE_SECTOR_LT,     *)
(* _MK, _EXT, _LE_IFF, _MEM_IFF).                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cut.ml";;
needs "Beal/beal_probe_calculus_sector.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cells and the parts of a cut.                                         *)
(* ------------------------------------------------------------------------- *)

let beal_cut_cell = new_definition
 `beal_cut_cell (a:real) (b:real) =
    if a < b then {beal_cone_sector_mk a b} else {}`;;

let beal_cut_parts = new_definition
 `beal_cut_parts (c:beal_cut) =
    beal_cut_j c INSERT
    (beal_cut_cell (beal_cone_sector_lo (beal_cut_i c))
                   (beal_cone_sector_lo (beal_cut_j c)) UNION
     beal_cut_cell (beal_cone_sector_hi (beal_cut_j c))
                   (beal_cone_sector_hi (beal_cut_i c)))`;;

let BEAL_CUT_FINITE_CELL = prove
 (`!a b. FINITE (beal_cut_cell a b)`,
  ASM_SMT_TAC[beal_cut_cell; FINITE_SING; FINITE_EMPTY]);;

let BEAL_CUT_FINITE_PARTS = prove
 (`!c. FINITE (beal_cut_parts c)`,
  REWRITE_TAC[beal_cut_parts; FINITE_INSERT; FINITE_UNION;
              BEAL_CUT_FINITE_CELL]);;

let BEAL_CUT_MEM_CELL = prove
 (`!sk a b. sk IN beal_cut_cell a b <=>
            beal_cone_sector_lo sk = a /\ beal_cone_sector_hi sk = b`,
  ASM_SMT_TAC[beal_cut_cell; BEAL_CONE_SECTOR_EXT;
    BEAL_CONE_SECTOR_MK; BEAL_CONE_SECTOR_LT]);;

let BEAL_CUT_MEM_PARTS_IFF = prove
 (`!c sk. sk IN beal_cut_parts c <=>
          sk = beal_cut_j c \/
          beal_cone_sector_lo sk = beal_cone_sector_lo (beal_cut_i c) /\
          beal_cone_sector_hi sk = beal_cone_sector_lo (beal_cut_j c) \/
          beal_cone_sector_lo sk = beal_cone_sector_hi (beal_cut_j c) /\
          beal_cone_sector_hi sk = beal_cone_sector_hi (beal_cut_i c)`,
  REWRITE_TAC[beal_cut_parts; IN_INSERT; IN_UNION; BEAL_CUT_MEM_CELL]);;

let BEAL_CUT_MEM_PARTS = prove
 (`!c. beal_cut_j c IN beal_cut_parts c`,
  REWRITE_TAC[beal_cut_parts; IN_INSERT]);;

let BEAL_CUT_PARTITION_PARTS = prove
 (`!c. beal_cone_sector_partition (beal_cut_i c) (beal_cut_parts c)`,
  GEN_TAC THEN
  REWRITE_TAC[beal_cone_sector_partition; BEAL_CUT_FINITE_PARTS;
              BEAL_CUT_MEM_PARTS_IFF] THEN
  MP_TAC(SPEC_ALL BEAL_CUT_LE) THEN
  REWRITE_TAC[BEAL_CONE_SECTOR_LE_IFF] THEN
  MP_TAC(SPEC `beal_cut_j c` BEAL_CONE_SECTOR_LT) THEN
  MAP_EVERY ABBREV_TAC [`ci = beal_cut_i c`; `cj = beal_cut_j c`] THEN
  DISCH_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[beal_cone_sector_apart; BEAL_CONE_SECTOR_EXT] THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `r:real` THEN REWRITE_TAC[BEAL_CONE_SECTOR_MEM_IFF] THEN
    ASM_SMT_TAC[BEAL_CONE_SECTOR_MK]]);;

let BEAL_CUT_CELL_CARD_LE = prove
 (`!a b. CARD (beal_cut_cell a b) <= 1`,
  ASM_SMT_TAC[beal_cut_cell; CARD_SING; CARD_CLAUSES]);;

let BEAL_CUT_CARD_PARTS_LE_THREE = prove
 (`!c. CARD (beal_cut_parts c) <= 3`,
  ASM_SMT_TAC[beal_cut_parts; BEAL_CUT_FINITE_CELL; BEAL_CUT_CELL_CARD_LE;
    CARD_UNION_LE; CARD_CLAUSES; FINITE_UNION]);;

let BEAL_CUT_PARTS_SELF = prove
 (`!c. beal_cut_j c = beal_cut_i c ==> beal_cut_parts c = {beal_cut_i c}`,
  ASM_SIMP_TAC[beal_cut_parts; beal_cut_cell; REAL_LT_REFL; UNION_EMPTY]);;

type_invention_error := false;;
