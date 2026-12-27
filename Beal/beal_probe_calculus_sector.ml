(* ========================================================================= *)
(* Sectors that lie apart, the split of a sector in two, and the finite      *)
(* partitions of a sector.                                                   *)
(*                                                                           *)
(*   beal_cone_sector_apart si sj       si and sj do not overlap: one ends   *)
(*                                      at or before the beginning of the    *)
(*                                      other                                *)
(*   beal_cone_sector_split si sj sk    si is cut into sj, its left part,    *)
(*                                      and sk, its right part               *)
(*   beal_cone_sector_partition si p    p is a finite set of sectors inside  *)
(*                                      si, pairwise apart, that cover si    *)
(*                                      (p:beal_sector->bool; FINITE p is a  *)
(*                                      conjunct)                            *)
(* (beal_cone_sector_bisect is in Beal/beal_probe_calculus_partition.ml.)    *)
(*                                                                           *)
(* Inputs: Beal/beal_cone_sector.ml (beal_sector, beal_cone_sector_lo, _hi,  *)
(* _le, _set).                                                               *)
(* Theorems (proved by the arithmetic of the endpoints: BEAL_CONE_SECTOR_LT, *)
(* BEAL_CONE_SECTOR_LE_IFF):                                                 *)
(*   BEAL_CONE_SECTOR_APART_SYMM         apart is symmetric                  *)
(*   BEAL_CONE_SECTOR_SPLIT_LEFT_LE      the left part lies in the sector    *)
(*   BEAL_CONE_SECTOR_SPLIT_RIGHT_LE     the right part lies in the sector   *)
(*   BEAL_CONE_SECTOR_SPLIT_APART        the two parts lie apart             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_sector.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_cone_sector_apart = new_definition
 `beal_cone_sector_apart (si:beal_sector) (sj:beal_sector) <=>
    beal_cone_sector_hi si <= beal_cone_sector_lo sj \/
    beal_cone_sector_hi sj <= beal_cone_sector_lo si`;;

let beal_cone_sector_split = new_definition
 `beal_cone_sector_split (si:beal_sector) (sj:beal_sector)
                         (sk:beal_sector) <=>
    beal_cone_sector_lo si = beal_cone_sector_lo sj /\
    beal_cone_sector_hi sj = beal_cone_sector_lo sk /\
    beal_cone_sector_hi sk = beal_cone_sector_hi si`;;

(* The partitions of si: finite, inside si, pairwise apart, covering si *)
let beal_cone_sector_partition = new_definition
 `beal_cone_sector_partition (si:beal_sector) (p:beal_sector->bool) <=>
    FINITE p /\
    (!sj. sj IN p ==> beal_cone_sector_le sj si) /\
    (!sj sk. sj IN p /\ sk IN p /\ ~(sj = sk)
             ==> beal_cone_sector_apart sj sk) /\
    (!r. r IN beal_cone_sector_set si
         ==> ?sj. sj IN p /\ r IN beal_cone_sector_set sj)`;;

(* ------------------------------------------------------------------------- *)
(* The four theorems.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_SECTOR_APART_SYMM = prove
 (`!si sj. beal_cone_sector_apart si sj ==> beal_cone_sector_apart sj si`,
  REWRITE_TAC[beal_cone_sector_apart] THEN REAL_ARITH_TAC);;

let BEAL_CONE_SECTOR_SPLIT_LEFT_LE = prove
 (`!si sj sk. beal_cone_sector_split si sj sk ==> beal_cone_sector_le sj si`,
  ASM_SMT_TAC[beal_cone_sector_split; BEAL_CONE_SECTOR_LE_IFF;
    BEAL_CONE_SECTOR_LT]);;

let BEAL_CONE_SECTOR_SPLIT_RIGHT_LE = prove
 (`!si sj sk. beal_cone_sector_split si sj sk ==> beal_cone_sector_le sk si`,
  ASM_SMT_TAC[beal_cone_sector_split; BEAL_CONE_SECTOR_LE_IFF;
    BEAL_CONE_SECTOR_LT]);;

let BEAL_CONE_SECTOR_SPLIT_APART = prove
 (`!si sj sk. beal_cone_sector_split si sj sk ==> beal_cone_sector_apart sj sk`,
  REWRITE_TAC[beal_cone_sector_split; beal_cone_sector_apart] THEN
  REAL_ARITH_TAC);;

type_invention_error := false;;
