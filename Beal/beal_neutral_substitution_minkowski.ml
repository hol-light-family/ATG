(* ========================================================================= *)
(* Boxes of rows at the finite places of a number field (a frame of two rows *)
(* and two radii) and the adelic Minkowski bound in rank two: for boxes of   *)
(* unit determinant at all finite places, standard at almost all of them,    *)
(* there is a nonzero row of K^2 in all of them whose archimedean size is at *)
(* most exp(C - m / 2), m a mean below the logarithmic volumes.              *)
(*                                                                           *)
(* The constants (prefix beal_ns_).                                          *)
(*   :beal_ns_box                  the type of boxes:                        *)
(*                                 ((K#K)#(K#K))#(real#real), the pair       *)
(*                                 (b,w) = ((b 0,b 1),(w 0,w 1))             *)
(*   beal_ns_box k B               validity of a box                         *)
(*   beal_ns_box_b B, beal_ns_box_w B   the rows, the radii (in log units)   *)
(*   beal_ns_box_std k             the standard box                          *)
(*   beal_ns_box_det k B           the determinant of the rows               *)
(*   beal_ns_box_vol B             the logarithmic volume w 0 + w 1          *)
(*   beal_ns_box_unit_det k B v    the determinant has absolute value 1 at v *)
(*   beal_ns_box_exact k B v       both radii are values of the absolute     *)
(*                                 value at v                                *)
(*   beal_ns_box_contains k B v x  the row x lies in the box at v            *)
(* Theorems: BEAL_NS_BOX_UNIT_DET_STD, _VOL_STD, _EXACT_STD (the standard    *)
(* box) and BEAL_NS_BOX_MINKOWSKI (the Minkowski bound).                     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - K is the type of the number field, k:K ring with number_field k (the    *)
(*   type abbreviation contains the type variable K); a finite place is      *)
(*   v IN tr_arith_fin_place k with the absolute value                       *)
(*   tr_arith_fin_place_abv k v, an infinite place is v IN infinite_places k *)
(*   (a function K->real), and a function on the places is r on the sum type *)
(*   (K->real)+(K->bool): r (INL v) at an infinite place v, r (INR v) at a   *)
(*   finite place v; that r has the mean m is tr_arith_gauge_has_mean k r m  *)
(*   (Tensor/tr_arith_place_defs.ml, Tensor/tr_arith_gauge_basic.ml).        *)
(* - A row is a pair (as the rows of Beal/beal_spectral.ml); a box is the    *)
(*   pair of the pair of its rows and the pair of its radii. beal_ns_box k B *)
(*   says that the four entries lie in the carrier of k. The arithmetic is   *)
(*   that of the ring k (ring_add k, ring_mul k, ring_sub k). In             *)
(*   beal_ns_box_exact and beal_ns_box_contains the quantifiers are over the *)
(*   carrier of k.                                                           *)
(* - That a family of boxes is standard at almost all finite places is       *)
(*   FINITE of the set of the finite places v with                           *)
(*   ~(ff v = beal_ns_box_std k) (the family is the variable ff: F is a HOL  *)
(*   constant).                                                              *)
(* - BEAL_NS_BOX_MINKOWSKI is the theorem PBEAL_X2_BOX_MINKOWSKI of          *)
(*   Beal/pbeal_x2b.ml (proved there from a rank-two lattice statement and   *)
(*   NUMBER_FIELD_IDEAL_MINKOWSKI), instantiated at the four components of   *)
(*   the boxes. In it A0 is any finite set: the hypothesis that A0 consists  *)
(*   of finite places of k is not needed. The typing of the family,          *)
(*   beal_ns_box k (ff v) at every finite place, is a hypothesis; the row x  *)
(*   found has its entries in k.                                             *)
(* Lemmas: BEAL_NS_BOX_CLAUSES (the pair), _EQ_STD (equality with the        *)
(* standard box, by components), _STD (the typing of beal_ns_box_std),       *)
(* _DET_STD, _CONTAINS_STD (the standard box contains exactly the rows that  *)
(* are integral at v).                                                       *)
(* Inputs: Beal/pbeal_x2b.ml (PBEAL_X2_BOX_MINKOWSKI; with it                *)
(* Beal/pbeal_x2r.ml, ANT/minkowski_theory.ml,                               *)
(* Tensor/tr_arith_gauge_minkowski.ml); of the prelude:                      *)
(* Tensor/tr_arith_place_defs.ml.                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 21 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/pbeal_x2b.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Boxes: bounds parallel to a frame. The two rows need not be orthogonal.   *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_ns_box",`:((K#K)#(K#K))#(real#real)`);;

(* The pair of the rows (b 0,b 1) *)
let beal_ns_box_b = new_definition
 `beal_ns_box_b (B:beal_ns_box) = FST B`;;

(* The pair of the radii (w 0,w 1), in log units *)
let beal_ns_box_w = new_definition
 `beal_ns_box_w (B:beal_ns_box) = SND B`;;

(* Validity of a box: the entries of the rows are elements of K *)
let beal_ns_box = new_definition
 `beal_ns_box (k:K ring) (B:beal_ns_box) <=>
    FST(FST(beal_ns_box_b B)) IN ring_carrier k /\
    SND(FST(beal_ns_box_b B)) IN ring_carrier k /\
    FST(SND(beal_ns_box_b B)) IN ring_carrier k /\
    SND(SND(beal_ns_box_b B)) IN ring_carrier k`;;

(* The standard box *)
let beal_ns_box_std = new_definition
 `beal_ns_box_std (k:K ring) =
    ((ring_1 k,ring_0 k),(ring_0 k,ring_1 k)),(&0:real,&0:real)`;;

(* The determinant: b 0 0 * b 1 1 - b 0 1 * b 1 0 *)
let beal_ns_box_det = new_definition
 `beal_ns_box_det (k:K ring) (B:beal_ns_box) =
    ring_sub k
      (ring_mul k (FST(FST(beal_ns_box_b B))) (SND(SND(beal_ns_box_b B))))
      (ring_mul k (SND(FST(beal_ns_box_b B))) (FST(SND(beal_ns_box_b B))))`;;

let beal_ns_box_vol = new_definition
 `beal_ns_box_vol (B:beal_ns_box) =
    FST(beal_ns_box_w B) + SND(beal_ns_box_w B)`;;

let beal_ns_box_unit_det = new_definition
 `beal_ns_box_unit_det (k:K ring) (B:beal_ns_box) (v:K->bool) <=>
    tr_arith_fin_place_abv k v (beal_ns_box_det k B) = &1`;;

(* Both radii are values of the absolute value at v *)
let beal_ns_box_exact = new_definition
 `beal_ns_box_exact (k:K ring) (B:beal_ns_box) (v:K->bool) <=>
    (?a. a IN ring_carrier k /\
         tr_arith_fin_place_abv k v a = exp(FST(beal_ns_box_w B))) /\
    (?a. a IN ring_carrier k /\
         tr_arith_fin_place_abv k v a = exp(SND(beal_ns_box_w B)))`;;

(* x lies in the box at v: x = c 0 * b 0 + c 1 * b 1, |c i|_v <= exp (w i) *)
let beal_ns_box_contains = new_definition
 `beal_ns_box_contains (k:K ring) (B:beal_ns_box) (v:K->bool) (x:K#K) <=>
    ?c1 c2. c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
            tr_arith_fin_place_abv k v c1 <= exp(FST(beal_ns_box_w B)) /\
            tr_arith_fin_place_abv k v c2 <= exp(SND(beal_ns_box_w B)) /\
            x = (ring_add k (ring_mul k c1 (FST(FST(beal_ns_box_b B))))
                            (ring_mul k c2 (FST(SND(beal_ns_box_b B)))),
                 ring_add k (ring_mul k c1 (SND(FST(beal_ns_box_b B))))
                            (ring_mul k c2 (SND(SND(beal_ns_box_b B)))))`;;

(* The components of an explicit box *)
let BEAL_NS_BOX_CLAUSES = prove
 (`!(b:(K#K)#(K#K)) w. beal_ns_box_b (b,w) = b /\ beal_ns_box_w (b,w) = w`,
  REWRITE_TAC[beal_ns_box_b; beal_ns_box_w]);;

(* Equality with the standard box, by components *)
let BEAL_NS_BOX_EQ_STD = prove
 (`!(k:K ring) B.
        B = beal_ns_box_std k <=>
        FST(beal_ns_box_b B) = (ring_1 k,ring_0 k) /\
        SND(beal_ns_box_b B) = (ring_0 k,ring_1 k) /\
        FST(beal_ns_box_w B) = &0 /\ SND(beal_ns_box_w B) = &0`,
  ASM_SMT_TAC[beal_ns_box_std; beal_ns_box_b; beal_ns_box_w]);;

(* The standard box is a box *)
let BEAL_NS_BOX_STD = prove
 (`!k:K ring. beal_ns_box k (beal_ns_box_std k)`,
  REWRITE_TAC[beal_ns_box; beal_ns_box_std; beal_ns_box_b; RING_0; RING_1]);;

(* The determinant of the standard box *)
let BEAL_NS_BOX_DET_STD = prove
 (`!k:K ring. beal_ns_box_det k (beal_ns_box_std k) = ring_1 k`,
  GEN_TAC THEN SIMP_TAC[beal_ns_box_det; beal_ns_box_std; beal_ns_box_b;
    RING_MUL_LID; RING_1; RING_MUL_LZERO; RING_0; RING_SUB_RZERO]);;

let BEAL_NS_BOX_UNIT_DET_STD = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> beal_ns_box_unit_det k (beal_ns_box_std k) v`,
  ASM_SMT_TAC[beal_ns_box_unit_det; BEAL_NS_BOX_DET_STD; TR_ARITH_FIN_PLACE_ABV;
    ABSOLUTE_VALUE_1; NUMBER_FIELD_IMP_FIELD; field]);;

let BEAL_NS_BOX_VOL_STD = prove
 (`!k:K ring. beal_ns_box_vol (beal_ns_box_std k) = &0`,
  REWRITE_TAC[beal_ns_box_vol; beal_ns_box_std; beal_ns_box_w] THEN
  REAL_ARITH_TAC);;

let BEAL_NS_BOX_EXACT_STD = prove
 (`!(k:K ring) v.
        number_field k /\ v IN tr_arith_fin_place k
        ==> beal_ns_box_exact k (beal_ns_box_std k) v`,
  ASM_SMT_TAC[beal_ns_box_exact; beal_ns_box_std; beal_ns_box_w; REAL_EXP_0;
    RING_1; TR_ARITH_FIN_PLACE_ABV; ABSOLUTE_VALUE_1; NUMBER_FIELD_IMP_FIELD;
    field]);;

(* The standard box contains exactly the rows of K^2 that are integral at v *)
let BEAL_NS_BOX_CONTAINS_STD = prove
 (`!(k:K ring) v x.
        beal_ns_box_contains k (beal_ns_box_std k) v x <=>
        FST x IN ring_carrier k /\ SND x IN ring_carrier k /\
        tr_arith_fin_place_abv k v (FST x) <= &1 /\
        tr_arith_fin_place_abv k v (SND x) <= &1`,
  ASM_SMT_TAC[beal_ns_box_contains; beal_ns_box_std;
    beal_ns_box_w; beal_ns_box_b; REAL_EXP_0; RING_MUL_RID;
    RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* The Minkowski bound. Given local boxes with frames of unit determinant at *)
(* the finite places, find a simultaneous nonzero row whose archimedean size *)
(* (sup norm) is controlled by mean log-volume. The constant is uniform if   *)
(* the radii are realizable off a fixed finite set A0; the boxes are         *)
(* standard off a variable finite set. From PBEAL_X2_BOX_MINKOWSKI           *)
(* (Beal/pbeal_x2b.ml).                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_NS_BOX_MINKOWSKI = prove
 (`!(k:K ring) A0.
        number_field k /\ FINITE A0
        ==> ?C. !ff r m.
                  FINITE {v | v IN tr_arith_fin_place k /\
                              ~(ff v = beal_ns_box_std k)} /\
                  (!v. v IN tr_arith_fin_place k
                       ==> beal_ns_box k (ff v) /\
                           beal_ns_box_unit_det k (ff v) v) /\
                  (!v. v IN tr_arith_fin_place k /\ ~(v IN A0)
                       ==> beal_ns_box_exact k (ff v) v) /\
                  tr_arith_gauge_has_mean k r m /\
                  (!v. v IN tr_arith_fin_place k
                       ==> r (INR v) <= beal_ns_box_vol (ff v)) /\
                  (!v. v IN infinite_places k ==> r (INL v) <= &0)
                  ==> ?x. FST x IN ring_carrier k /\
                          SND x IN ring_carrier k /\
                          ~(x = (ring_0 k,ring_0 k)) /\
                          (!v. v IN tr_arith_fin_place k
                               ==> beal_ns_box_contains k (ff v) v x) /\
                          (!v. v IN infinite_places k
                               ==> v (FST x) <= exp(C - m / &2) /\
                                   v (SND x) <= exp(C - m / &2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `A0 INTER tr_arith_fin_place (k:K ring)`]
    PBEAL_X2_BOX_MINKOWSKI) THEN
  ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\v:K->bool. FST(beal_ns_box_b ((ff:(K->bool)->beal_ns_box) v))`;
    `\v:K->bool. SND(beal_ns_box_b ((ff:(K->bool)->beal_ns_box) v))`;
    `\v:K->bool. FST(beal_ns_box_w ((ff:(K->bool)->beal_ns_box) v))`;
    `\v:K->bool. SND(beal_ns_box_w ((ff:(K->bool)->beal_ns_box) v))`;
    `r:(K->real)+(K->bool)->real`; `m:real`]) THEN
  ASM_REWRITE_TAC[GSYM BEAL_NS_BOX_EQ_STD; IN_INTER] THEN
  ASM_SMT_TAC[beal_ns_box; beal_ns_box_unit_det; beal_ns_box_det;
    beal_ns_box_exact; beal_ns_box_vol; beal_ns_box_contains]);;

type_invention_error := false;;
