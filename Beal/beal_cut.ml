(* ========================================================================= *)
(* Cuts: a cut is a pair of sectors J <= I (a reading has input type I and   *)
(* is asked for across J), and the full cut of a sector.                     *)
(*                                                                           *)
(*   :beal_cut                         the type of cuts                      *)
(*   beal_cut_i c, beal_cut_j c        the sectors I and J of the cut c      *)
(*   beal_cut_mk si sj                 the cut with I = si and J = sj        *)
(*   beal_cut_full si                  the full cut of si: I = J = si        *)
(*                                     (BEAL_CUT_FULL_I, BEAL_CUT_FULL_J)    *)
(*                                                                           *)
(* Encoding (as in Beal/beal_cone_sector.ml).                                *)
(* - beal_cut is a new type whose elements are the pairs (I,J) of sectors    *)
(*   with beal_cone_sector_le J I, so no theorem needs a validity hypothesis *)
(*   and cuts are equal iff their two sectors are (BEAL_CUT_EXT). That       *)
(*   J <= I is BEAL_CUT_LE. beal_cut_mk si sj is meaningful for              *)
(*   beal_cone_sector_le sj si (BEAL_CUT_MK); otherwise it is an unspecified *)
(*   cut.                                                                    *)
(* - Sector variables are si, sj; cuts are c, d.                             *)
(* Inputs: Beal/beal_cone_sector.ml (the type beal_sector and                *)
(* beal_cone_sector_le; the existence theorem BEAL_CUT_EXISTS of the type    *)
(* uses the definition of beal_cone_sector_le only).                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_sector.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The type of cuts.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_CUT_EXISTS = prove
 (`?c:beal_sector#beal_sector. beal_cone_sector_le (SND c) (FST c)`,
  EXISTS_TAC `(beal_cone_sector_default,beal_cone_sector_default)` THEN
  REWRITE_TAC[beal_cone_sector_le; SUBSET_REFL]);;

let BEAL_CUT_TYBIJ = new_type_definition "beal_cut"
  ("beal_cut_abs","beal_cut_rep") BEAL_CUT_EXISTS;;

let beal_cut_i = new_definition
 `beal_cut_i (c:beal_cut) = FST(beal_cut_rep c)`;;

let beal_cut_j = new_definition
 `beal_cut_j (c:beal_cut) = SND(beal_cut_rep c)`;;

let beal_cut_mk = new_definition
 `beal_cut_mk (si:beal_sector) (sj:beal_sector) = beal_cut_abs(si,sj)`;;

let BEAL_CUT_LE = prove
 (`!c. beal_cone_sector_le (beal_cut_j c) (beal_cut_i c)`,
  ASM_SMT_TAC[beal_cut_i; beal_cut_j; BEAL_CUT_TYBIJ]);;

(* The constructor *)
let BEAL_CUT_MK = prove
 (`!si sj. beal_cone_sector_le sj si
           ==> beal_cut_i (beal_cut_mk si sj) = si /\
               beal_cut_j (beal_cut_mk si sj) = sj`,
  ASM_SMT_TAC[beal_cut_i; beal_cut_j; beal_cut_mk; BEAL_CUT_TYBIJ]);;

let BEAL_CUT_EXT = prove
 (`!c d. c = d <=>
         beal_cut_i c = beal_cut_i d /\ beal_cut_j c = beal_cut_j d`,
  ASM_SMT_TAC[beal_cut_i; beal_cut_j; BEAL_CUT_TYBIJ]);;

(* ------------------------------------------------------------------------- *)
(* The full cut.                                                             *)
(* ------------------------------------------------------------------------- *)

let beal_cut_full = new_definition
 `beal_cut_full (si:beal_sector) = beal_cut_mk si si`;;

let BEAL_CUT_FULL_I = prove
 (`!si. beal_cut_i (beal_cut_full si) = si`,
  ASM_SMT_TAC[beal_cut_full; BEAL_CUT_MK; beal_cone_sector_le]);;

let BEAL_CUT_FULL_J = prove
 (`!si. beal_cut_j (beal_cut_full si) = si`,
  ASM_SMT_TAC[beal_cut_full; BEAL_CUT_MK; beal_cone_sector_le]);;

type_invention_error := false;;
