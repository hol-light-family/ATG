(* ========================================================================= *)
(* Centered integral boxes of coordinate vectors, their decoding in an       *)
(* integral basis, the sign flip of one row, the logarithm of the number of  *)
(* points of a box and of the number of values of a family of integers with  *)
(* bounded coordinates; reduction modulo a large integer is injective on a   *)
(* finite set of integers, and every finite family of integers has bounded   *)
(* coordinates.                                                              *)
(*                                                                           *)
(*   beal_stap_interval r              the integers a with                   *)
(*                                     |a| <= floor(exp r)                   *)
(*   beal_stap_box J S r   (r:B->real) the centered integral box indexed by  *)
(*                                     J CROSS S, with the row log-radii r   *)
(*   beal_stap_box_entry J S x j i     the integer at (j,i) of the element x *)
(*   beal_stap_box_mk J S g            the element with the entries g j i    *)
(*   beal_stap_box_val k J d w x j     row j of x, decoded in an integral    *)
(*                                     basis                                 *)
(* Theorems: BEAL_STAP_BOX_NONEMPTY, BEAL_STAP_BOX_FINITE;                   *)
(* BEAL_STAP_BOX_VAL_INJECTIVE, BEAL_STAP_BOX_VAL_BOUND,                     *)
(* BEAL_STAP_BOX_EXISTS_FLIP (decoding in an integral basis);                *)
(* BEAL_STAP_CARD_ICC, _CARD_INTERVAL, _LOG_CARD_BOX, _LOG_CARD_BOX_LE,      *)
(* _LOG_RANGE_LE, _LOG_LE_LOG_ADD, _LOG_WIDEN, _LOG_RANGE_SUB (counting);    *)
(* BEAL_STAP_EVENTUALLY_INJ_ON_MOD_O, BEAL_STAP_EXISTS_BOUND.                *)
(*                                                                           *)
(* Encoding (Beal/beal_residue.ml for bases).                                *)
(* - The index sets J (rows) and S (coordinates) are sets J:B->bool and      *)
(*   S:C->bool of any types; their finiteness is FINITE J, FINITE S.         *)
(* - A box is used as the carrier of an environment                          *)
(*   (Beal/beal_sector_tap_casting.ml), so it is a finite set of idx: the    *)
(*   set of the codes ixfun (J CROSS S) g of the functions g with g (j,i)    *)
(*   the code ixint a of an integer a of the interval of row j               *)
(*   (Tensor/tr_basic.ml: ixpi, ixfun, ixapp, ixint). An element of a box is *)
(*   x:idx with x IN beal_stap_box J S r; its integer at (j,i) is            *)
(*   beal_stap_box_entry J S x j i, and beal_stap_box_mk J S g is the        *)
(*   element with the entries g j i. These two constants are tied to the     *)
(*   box by BEAL_STAP_BOX_ENTRY, _MK, _ENTRY_MK, _MK_ENTRY, _EXT.            *)
(* - An integral basis is d:num, w:num->K with                               *)
(*   free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w, as in *)
(*   Beal/beal_residue.ml; then S is {i | i < d} and the coordinate i of y   *)
(*   is                                                                      *)
(*   basis_coordinates (integer_ring,ring_of_integers k) (ring_of_int k)     *)
(*                     d w y i : int.                                        *)
(*   The decoded element is beal_stap_box_val k J d w x : B->K, a function   *)
(*   in EXTENSIONAL J (it is compared by equality as a tapped value, so it   *)
(*   is normalized outside J), with values in                                *)
(*   the ring of integers on J (BEAL_STAP_BOX_VAL).                          *)
(* - The logarithm is lib_rlog (Tensor/lib_real_log.ml), in every statement  *)
(*   of the file; the numbers of elements are CARD of sets that the          *)
(*   hypotheses make finite; the integer part of x is the real floor x; the  *)
(*   cast of an integer a to the reals is real_of_int a.                     *)
(* - The set of the values of f on a finite set X is IMAGE f X. In           *)
(*   BEAL_STAP_LOG_RANGE_SUB the product of X and a box is                   *)
(*   ixprod X (beal_stap_box J S r') with X:idx->bool (the carrier of a      *)
(*   product environment, the form in which Beal/beal_sector_tap_casting.ml  *)
(*   applies it), the components of z are ixfst z and ixsnd z, and the       *)
(*   function is                                                             *)
(*   \z. RESTRICTION J (\j. ring_sub k (f (ixfst z) j) (val (ixsnd z) j)):   *)
(*   the number of its values is the number of functions on J only after     *)
(*   the restriction to J.                                                   *)
(* - Eventually in the modulus m is eventually ... sequentially; reduction   *)
(*   modulo m is beal_residue_mod_o_map k m.                                 *)
(* - BEAL_STAP_BOX_VAL_INJECTIVE, BEAL_STAP_BOX_VAL_BOUND and                *)
(*   BEAL_STAP_BOX_EXISTS_FLIP have FINITE J, because a box is a set of      *)
(*   codes of functions on J CROSS S.                                        *)
(* - BEAL_STAP_BOX_VAL_INJECTIVE is stated pointwise on J: two elements of a *)
(*   box with val x j = val y j for all j IN J are equal. This implies       *)
(*   injectivity for the equality of the functions, and it is the form that  *)
(*   Beal/beal_sector_tap_casting.ml applies.                                *)
(* - BEAL_STAP_BOX_EXISTS_FLIP: the bijection of the box with itself is a    *)
(*   function fl:idx->idx with BIJ fl box box.                               *)
(* - BEAL_STAP_LOG_RANGE_LE: the injectivity of c is asked on the range of f *)
(*   only, in the form                                                       *)
(*   (!j. j IN J ==> c (f x) j = c (f x') j) ==> f x = f x'  for x, x' IN X  *)
(*   (it is what the proof uses, and the form that holds for                 *)
(*   c = basis_coordinates, where the integers are a subset of the type K).  *)
(*   X is a set of any type there and in BEAL_STAP_EXISTS_BOUND.             *)
(* - BEAL_STAP_LOG_RANGE_SUB has the typing hypothesis                       *)
(*   f x j IN ring_carrier(ring_of_integers k) for x IN X, j IN J.           *)
(* - BEAL_STAP_EVENTUALLY_INJ_ON_MOD_O: the set s of integers is             *)
(*   s SUBSET ring_carrier(ring_of_integers k).                              *)
(* - BEAL_STAP_EXISTS_BOUND holds for every k, d, w, f and FINITE X (it      *)
(*   needs neither that w is a basis nor that f has integral values).        *)
(* - BEAL_STAP_BOX_VAL_INJECTIVE, BEAL_STAP_BOX_VAL_BOUND,                   *)
(*   BEAL_STAP_BOX_EXISTS_FLIP and BEAL_STAP_LOG_RANGE_SUB do not have the   *)
(*   hypothesis field k.                                                     *)
(* Lemmas: BEAL_STAP_INTERVAL_FINITE, _INTERVAL_0; BEAL_STAP_BOX_ENTRY, _MK, *)
(* _ENTRY_MK, _MK_ENTRY, _EXT (the code); BEAL_STAP_BOX_VAL (typing of       *)
(* beal_stap_box_val); BEAL_STAP_BOX_VAL_COORD (the coordinates of           *)
(* beal_stap_box_val k J d w x j are the entries of x in row j).             *)
(* Inputs: Beal/beal_residue.ml (beal_residue_mod_o_map with                 *)
(* BEAL_RESIDUE_MOD_O_MAP and BEAL_RESIDUE_MOD_O_EQ_ZERO; the encoding of    *)
(* bases); Tensor/tr_basic.ml (idx and its codes), Tensor/lib_real_log.ml    *)
(* (lib_rlog), Library/ring_det.ml (free_basis, basis_coordinates),          *)
(* ANT/numfield.ml (ring_of_integers), all through the preludes.             *)
(* Arithmetic priority: real (statements are typed explicitly).              *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 32 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_residue.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Boxes.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* The integers a with |a| <= floor(exp r) *)
let beal_stap_interval = new_definition
 `beal_stap_interval (r:real) =
    {a:int | --(int_of_real(floor(exp r))) <= a /\
             a <= int_of_real(floor(exp r))}`;;

(* The centered integral box indexed by J CROSS S, with row log-radii r *)
let beal_stap_box = new_definition
 `beal_stap_box (J:B->bool) (S:C->bool) (r:B->real) =
    ixpi (J CROSS S) (\p. IMAGE ixint (beal_stap_interval (r (FST p))))`;;

(* The entry at (j,i) of an element x of a box, as an integer *)
let beal_stap_box_entry = new_definition
 `beal_stap_box_entry (J:B->bool) (S:C->bool) (x:idx) (j:B) (i:C) =
    @a:int. ixint a = ixapp (J CROSS S) x (j,i)`;;

(* The element of a box with the entries g j i *)
let beal_stap_box_mk = new_definition
 `beal_stap_box_mk (J:B->bool) (S:C->bool) (g:B->C->int) =
    ixfun (J CROSS S) (\p. ixint (g (FST p) (SND p)))`;;

(* Decode each row of an element of a box in an integral basis *)
let beal_stap_box_val = new_definition
 `beal_stap_box_val (k:K ring) (J:B->bool) (d:num) (w:num->K) (x:idx) =
    RESTRICTION J
     (\j. ring_sum (ring_of_integers k) {i | i < d}
            (\i. ring_mul (ring_of_integers k)
                   (ring_of_int k (beal_stap_box_entry J {i | i < d} x j i))
                   (w i)))`;;

(* ------------------------------------------------------------------------- *)
(* The code of a box.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_STAP_INTERVAL_FINITE = prove
 (`!r. FINITE(beal_stap_interval r)`,
  GEN_TAC THEN REWRITE_TAC[beal_stap_interval; FINITE_INT_SEG]);;

let BEAL_STAP_INTERVAL_0 = prove
 (`!r. &0 IN beal_stap_interval r`,
  GEN_TAC THEN REWRITE_TAC[beal_stap_interval; IN_ELIM_THM] THEN
  ASM_SMT_TAC[REAL_OF_INT_OF_REAL; FLOOR; REAL_EXP_POS_LE]);;

let BEAL_STAP_BOX_ENTRY = prove
 (`!(J:B->bool) (S:C->bool) r x j i.
        FINITE J /\ FINITE S /\ x IN beal_stap_box J S r /\ j IN J /\ i IN S
        ==> beal_stap_box_entry J S x j i IN beal_stap_interval (r j)`,
  ASM_SMT_TAC[beal_stap_box; beal_stap_box_entry; TR_BASIC_IN_IXPI;
    TR_BASIC_IXAPP_IXFUN; FINITE_CROSS; IN_CROSS; IN_IMAGE; TR_BASIC_IXNUM_INJ]);;

let BEAL_STAP_BOX_MK = prove
 (`!(J:B->bool) (S:C->bool) r g.
        FINITE J /\ FINITE S /\
        (!j i. j IN J /\ i IN S ==> g j i IN beal_stap_interval (r j))
        ==> beal_stap_box_mk J S g IN beal_stap_box J S r`,
  ASM_SMT_TAC[beal_stap_box; beal_stap_box_mk; TR_BASIC_IN_IXPI; IN_CROSS;
    FUN_IN_IMAGE]);;

let BEAL_STAP_BOX_ENTRY_MK = prove
 (`!(J:B->bool) (S:C->bool) g j i.
        FINITE J /\ FINITE S /\ j IN J /\ i IN S
        ==> beal_stap_box_entry J S (beal_stap_box_mk J S g) j i = g j i`,
  ASM_SMT_TAC[beal_stap_box_entry; beal_stap_box_mk; TR_BASIC_IXAPP_IXFUN;
    FINITE_CROSS; IN_CROSS; TR_BASIC_IXNUM_INJ]);;

let BEAL_STAP_BOX_MK_ENTRY = prove
 (`!(J:B->bool) (S:C->bool) r x.
        FINITE J /\ FINITE S /\ x IN beal_stap_box J S r
        ==> beal_stap_box_mk J S (beal_stap_box_entry J S x) = x`,
  ASM_SMT_TAC[beal_stap_box; TR_BASIC_IN_IXPI; beal_stap_box_mk; TR_BASIC_IXFUN_EQ;
    FINITE_CROSS; beal_stap_box_entry;
    TR_BASIC_IXAPP_IXFUN; IN_IMAGE]);;

(* Extensionality for the elements of a box *)
let BEAL_STAP_BOX_EXT = prove
 (`!(J:B->bool) (S:C->bool) r x y.
        FINITE J /\ FINITE S /\
        x IN beal_stap_box J S r /\ y IN beal_stap_box J S r /\
        (!j i. j IN J /\ i IN S
               ==> beal_stap_box_entry J S x j i =
                   beal_stap_box_entry J S y j i)
        ==> x = y`,
  ASM_SMT_TAC[BEAL_STAP_BOX_MK_ENTRY; beal_stap_box_mk; TR_BASIC_IXFUN_EQ;
    FINITE_CROSS; IN_CROSS]);;

let BEAL_STAP_BOX_NONEMPTY = prove
 (`!(J:B->bool) (S:C->bool) r. ~(beal_stap_box J S r = {})`,
  ASM_SMT_TAC[beal_stap_box; TR_BASIC_IXPI_EQ_EMPTY; IMAGE_EQ_EMPTY;
    BEAL_STAP_INTERVAL_0]);;

let BEAL_STAP_BOX_FINITE = prove
 (`!(J:B->bool) (S:C->bool) r.
        FINITE J /\ FINITE S ==> FINITE(beal_stap_box J S r)`,
  ASM_SMT_TAC[beal_stap_box; TR_BASIC_FINITE_IXPI; FINITE_CROSS; FINITE_IMAGE;
    BEAL_STAP_INTERVAL_FINITE]);;

(* The values of beal_stap_box_val on J are integers of k (for every x) *)
let BEAL_STAP_BOX_VAL = prove
 (`!(k:K ring) (J:B->bool) d w x j.
        j IN J
        ==> beal_stap_box_val k J d w x j IN
            ring_carrier(ring_of_integers k)`,
  SIMP_TAC[beal_stap_box_val; RESTRICTION; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Decoding in an integral basis.                                            *)
(* ------------------------------------------------------------------------- *)

(* the coordinates of beal_stap_box_val k J d w x j are the entries of row j *)
(* (for every x)                                                             *)
let BEAL_STAP_BOX_VAL_COORD = prove
 (`!(k:K ring) (J:B->bool) d w x j i.
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w /\
        j IN J /\ i < d
        ==> basis_coordinates (integer_ring,ring_of_integers k)
              (ring_of_int k) d w (beal_stap_box_val k J d w x j) i =
            beal_stap_box_entry J {i | i < d} x j i`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[beal_stap_box_val; RESTRICTION] THEN
  MATCH_MP_TAC BASIS_COORDINATES_LINCOMB THEN
  ASM_SMT_TAC[INTEGER_RING; RING_OF_INTEGERS;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let BEAL_STAP_BOX_VAL_INJECTIVE = prove
 (`!(k:K ring) (J:B->bool) d w r x y.
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w /\
        FINITE J /\
        x IN beal_stap_box J {i | i < d} r /\
        y IN beal_stap_box J {i | i < d} r /\
        (!j. j IN J
             ==> beal_stap_box_val k J d w x j = beal_stap_box_val k J d w y j)
        ==> x = y`,
  ASM_SMT_TAC[BEAL_STAP_BOX_EXT; FINITE_NUMSEG_LT; BEAL_STAP_BOX_VAL_COORD]);;

let BEAL_STAP_BOX_VAL_BOUND = prove
 (`!(k:K ring) (J:B->bool) d w r x j i.
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w /\
        FINITE J /\ x IN beal_stap_box J {i | i < d} r /\ j IN J /\ i < d
        ==> abs(real_of_int
                 (basis_coordinates (integer_ring,ring_of_integers k)
                    (ring_of_int k) d w (beal_stap_box_val k J d w x j) i))
            <= exp(r j)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_STAP_BOX_VAL_COORD] THEN
  MP_TAC(ISPECL [`J:B->bool`; `{i:num | i < d}`; `r:B->real`; `x:idx`;
                 `j:B`; `i:num`] BEAL_STAP_BOX_ENTRY) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; beal_stap_interval; int_le;
    int_neg_th] THEN
  ASM_SMT_TAC[REAL_OF_INT_OF_REAL; FLOOR]);;

(* Change the sign of row j *)
let BEAL_STAP_BOX_EXISTS_FLIP = prove
 (`!(k:K ring) (J:B->bool) d w r j.
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w /\
        FINITE J /\ j IN J
        ==> ?fl. BIJ fl (beal_stap_box J {i | i < d} r)
                        (beal_stap_box J {i | i < d} r) /\
                 (!x. x IN beal_stap_box J {i | i < d} r
                      ==> beal_stap_box_val k J d w (fl x) j =
                          ring_neg k (beal_stap_box_val k J d w x j)) /\
                 (!x j'. x IN beal_stap_box J {i | i < d} r /\
                         j' IN J /\ ~(j' = j)
                         ==> beal_stap_box_val k J d w (fl x) j' =
                             beal_stap_box_val k J d w x j')`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = {i:num | i < d}` THEN
  SUBGOAL_THEN `FINITE (S:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
  ABBREV_TAC
   `fl = \x. beal_stap_box_mk (J:B->bool) (S:num->bool)
               (\j' i. if j' = j then --(beal_stap_box_entry J S x j' i)
                       else beal_stap_box_entry J S x j' i)` THEN
  SUBGOAL_THEN
   `!x j' i. j' IN J /\ i IN S
             ==> beal_stap_box_entry (J:B->bool) (S:num->bool)
                   ((fl:idx->idx) x) j' i =
                 (if j' = j then --(beal_stap_box_entry J S x j' i)
                  else beal_stap_box_entry J S x j' i)`
  (LABEL_TAC "ent") THENL
   [ASM_SMT_TAC[BEAL_STAP_BOX_ENTRY_MK];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN beal_stap_box (J:B->bool) (S:num->bool) r
        ==> (fl:idx->idx) x IN beal_stap_box J S r`
  (LABEL_TAC "mem") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "fl" THEN
    MATCH_MP_TAC BEAL_STAP_BOX_MK THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`J:B->bool`; `S:num->bool`; `r:B->real`; `x:idx`;
                   `j':B`; `i:num`] BEAL_STAP_BOX_ENTRY) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[beal_stap_interval; IN_ELIM_THM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN beal_stap_box (J:B->bool) (S:num->bool) r
        ==> (fl:idx->idx) (fl x) = x`
  (LABEL_TAC "inv") THENL
   [ASM_SMT_TAC[BEAL_STAP_BOX_EXT];
    ALL_TAC] THEN
  EXISTS_TAC `fl:idx->idx` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ; SURJ];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[beal_stap_box_val; RESTRICTION] THEN
    SUBST1_TAC(SYM(ISPEC `k:K ring` (el 2 (CONJUNCTS RING_OF_INTEGERS)))) THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_NEG o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_MUL THEN
      REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
      UNDISCH_TAC `(i:num) IN S` THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_ELIM_THM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT_NEG; el 4 (CONJUNCTS RING_OF_INTEGERS);
      el 2 (CONJUNCTS RING_OF_INTEGERS)] THEN
    MATCH_MP_TAC RING_MUL_LNEG THEN REWRITE_TAC[RING_OF_INT] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] RING_OF_INTEGERS_SUBSET) THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
    UNDISCH_TAC `(i:num) IN S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[beal_stap_box_val; RESTRICTION] THEN
    ASM_SMT_TAC[RING_SUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Counting.                                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_STAP_CARD_ICC = prove
 (`!a b:int.
        a <= b
        ==> &(CARD {x:int | a <= x /\ x <= b}) =
            real_of_int b - real_of_int a + &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] REAL_CARD_INTSEG_INT) THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT; GSYM int_lt; GSYM INT_NOT_LE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `{x | integer x /\ real_of_int a <= x /\ x <= real_of_int b} =
    IMAGE real_of_int {x:int | a <= x /\ x <= b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[REAL_OF_INT_OF_REAL; INTEGER_REAL_OF_INT];
    ASM_SMT_TAC[CARD_IMAGE_INJ; FINITE_INT_SEG]]);;

let BEAL_STAP_CARD_INTERVAL = prove
 (`!r. &(CARD(beal_stap_interval r)) = &2 * floor(exp r) + &1`,
  GEN_TAC THEN REWRITE_TAC[beal_stap_interval] THEN
  MP_TAC(SPECL [`--(int_of_real(floor(exp r)))`; `int_of_real(floor(exp r))`]
    BEAL_STAP_CARD_ICC) THEN
  MP_TAC(SPEC `r:real` BEAL_STAP_INTERVAL_0) THEN
  REWRITE_TAC[beal_stap_interval; IN_ELIM_THM] THEN
  ASM_SMT_TAC[REAL_OF_INT_OF_REAL; FLOOR]);;

let BEAL_STAP_LOG_CARD_BOX = prove
 (`!(J:B->bool) (S:C->bool) r.
        FINITE J /\ FINITE S
        ==> lib_rlog(&(CARD(beal_stap_box J S r))) =
            sum (J CROSS S)
                (\p. lib_rlog(&2 * floor(exp(r(FST p))) + &1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:real. &0 < &2 * floor(exp x) + &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[FLOOR_POS_LE; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD(beal_stap_box (J:B->bool) (S:C->bool) r)) =
    product (J CROSS S) (\p. &2 * floor(exp(r(FST p))) + &1)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_stap_box; TR_BASIC_CARD_IXPI; FINITE_CROSS; FINITE_IMAGE;
     BEAL_STAP_INTERVAL_FINITE; REAL_OF_NUM_NPRODUCT; PRODUCT_EQ;
     BEAL_STAP_CARD_INTERVAL; CARD_IMAGE_INJ; TR_BASIC_IXNUM_INJ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_POS_LT; FINITE_CROSS; LIB_RLOG_POS; LOG_PRODUCT]);;

let BEAL_STAP_LOG_CARD_BOX_LE = prove
 (`!(J:B->bool) (S:C->bool) r R.
        FINITE J /\ FINITE S /\ &0 <= R /\ (!j. j IN J ==> r j <= R)
        ==> lib_rlog(&(CARD(beal_stap_box J S r))) <=
            &(CARD(J CROSS S)) * (R + &2)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_STAP_LOG_CARD_BOX] THEN
  MATCH_MP_TAC SUM_BOUND THEN ASM_SIMP_TAC[FINITE_CROSS; FORALL_PAIR_THM;
    IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`j:B`; `i:C`] THEN STRIP_TAC THEN
  MP_TAC(SPEC `exp((r:B->real) j)` FLOOR) THEN STRIP_TAC THEN
  MP_TAC(SPEC `exp((r:B->real) j)` FLOOR_POS_LE) THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &2 * floor(exp((r:B->real) j)) + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `exp((r:B->real) j) <= exp R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_EXP_MONO_LE]; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN
  TRANS_TAC REAL_LE_TRANS `exp R * &3` THEN ASM_SMT_TAC[REAL_LE_LMUL;
    REAL_EXP_LE_X]);;

let BEAL_STAP_LOG_RANGE_LE = prove
 (`!(X:D->bool) (J:B->bool) (f:D->E) (c:E->B->int) lo hi.
        FINITE X /\ ~(X = {}) /\ FINITE J /\
        (!x x'. x IN X /\ x' IN X /\
                (!j. j IN J ==> c (f x) j = c (f x') j)
                ==> f x = f x') /\
        (!x j. x IN X /\ j IN J
               ==> lo j <= real_of_int(c (f x) j) /\
                   real_of_int(c (f x) j) <= hi j)
        ==> lib_rlog(&(CARD(IMAGE f X))) <=
            sum J (\j. lib_rlog(hi j - lo j + &1))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `s = \j:B. {a:int | lo j <= real_of_int a /\ real_of_int a <= hi j}` THEN
  SUBGOAL_THEN
   `!j:B. (s j:int->bool) SUBSET
          {a | --(int_of_real(floor(--(lo j)))) <= a /\
               a <= int_of_real(floor(hi j))}`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "s" THEN ASM_SMT_TAC[REAL_OF_INT_OF_REAL; FLOOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:B. FINITE(s j:int->bool)` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SMT_TAC[FINITE_SUBSET; FINITE_INT_SEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:B. j IN J
          ==> &1 <= &(CARD(s j:int->bool)) /\
              &(CARD(s j)) <= hi j - lo j + &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:B` THEN DISCH_TAC THEN
    UNDISCH_TAC `~(X:D->bool = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `x0:D`) THEN
    SUBGOAL_THEN `(c:E->B->int) ((f:D->E) x0) j IN s j` ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[CARD_EQ_0];
      ALL_TAC] THEN
    ASM_SMT_TAC[CARD_SUBSET; FINITE_INT_SEG; BEAL_STAP_CARD_ICC;
      REAL_OF_INT_OF_REAL; FLOOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (f:D->E) X) <= nproduct (J:B->bool) (\j. CARD(s j:int->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`J:B->bool`; `s:B->int->bool`]
      TR_BASIC_CARD_CARTESIAN_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    TRANS_TAC LE_TRANS
     `CARD(IMAGE (\y. RESTRICTION (J:B->bool) ((c:E->B->int) y))
                 (IMAGE (f:D->E) X))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[FINITE_IMAGE; IMP_CONJ;
        RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RESTRICTION_EXTENSION];
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
        IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `x:D` THEN DISCH_TAC THEN
      SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
      EXPAND_TAC "s" THEN
      ASM_SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (J:B->bool) (\j. log(&(CARD(s j:int->bool))))` THEN
  ASM_SMT_TAC[LOG_MONO_LE_IMP; REAL_OF_NUM_NPRODUCT;
    LOG_PRODUCT; SUM_LE; LIB_RLOG_POS; CARD_EQ_0; FINITE_IMAGE;
      IMAGE_EQ_EMPTY]);;

let BEAL_STAP_LOG_LE_LOG_ADD = prove
 (`!x y dl.
        &0 < x /\ &0 < y /\ x <= y + y * dl
        ==> lib_rlog x <= lib_rlog y + dl`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LIB_RLOG_POS] THEN
  SUBGOAL_THEN `log x = log y + log(x / y)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[LOG_DIV] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_LADD] THEN
  MP_TAC(SPEC `x / y - &1` LOG_LE_STRONG) THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 + (a - &1) = a`; REAL_LT_DIV] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SIMP_TAC[REAL_LE_SUB_RADD; REAL_LE_LDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_STAP_LOG_WIDEN = prove
 (`!r l. &0 <= r /\ &0 <= l
         ==> lib_rlog(&2 * (exp r + exp(r + l)) + &1) <=
             lib_rlog(&2 * floor(exp(r + l)) + &1) + &4 * exp(--l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_STAP_LOG_LE_LOG_ADD THEN
  MP_TAC(SPEC `exp(r + l)` FLOOR) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= exp r /\ &1 <= exp(r + l)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LE_X];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp r <= (&2 * floor(exp(r + l)) + &1) * exp(--l)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `exp r = exp(r + l) * exp(--l)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_STAP_LOG_RANGE_SUB = prove
 (`!(k:K ring) (J:B->bool) d w (X:idx->bool) r f l.
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w /\
        FINITE J /\ FINITE X /\ ~(X = {}) /\
        (!x j. x IN X /\ j IN J
               ==> f x j IN ring_carrier(ring_of_integers k)) /\
        (!j. j IN J ==> &0 <= r j) /\
        (!x j i. x IN X /\ j IN J /\ i < d
                 ==> abs(real_of_int
                          (basis_coordinates (integer_ring,ring_of_integers k)
                             (ring_of_int k) d w (f x j) i))
                     <= exp(r j)) /\
        &0 <= l
        ==> lib_rlog(&(CARD(IMAGE
              (\z. RESTRICTION J
                     (\j. ring_sub k (f (ixfst z) j)
                            (beal_stap_box_val k J d w (ixsnd z) j)))
              (ixprod X (beal_stap_box J {i | i < d} (\j. r j + l)))))) <=
            lib_rlog(&(CARD(beal_stap_box J {i | i < d} (\j. r j + l)))) +
            &(CARD(J CROSS {i | i < d})) * (&4 * exp(--l))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = {i:num | i < d}` THEN
  SUBGOAL_THEN `FINITE (S:num->bool) /\ (!i. i IN S <=> i < d)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `bx = beal_stap_box (J:B->bool) (S:num->bool) (\j. r j + l)` THEN
  SUBGOAL_THEN `FINITE (bx:idx->bool) /\ ~(bx = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "bx" THEN
    ASM_SIMP_TAC[BEAL_STAP_BOX_FINITE; BEAL_STAP_BOX_NONEMPTY];
    ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[RING_OF_INTEGERS]
   (ISPEC `ring_of_integers (k:K ring)`
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT)) THEN
  ABBREV_TAC
   `g = \x y j. ring_sub k ((f:idx->B->K) x j)
                           (beal_stap_box_val k J d w y j)` THEN
  SUBGOAL_THEN
   `!x y j. x IN X /\ j IN J
            ==> (g:idx->idx->B->K) x y j IN ring_carrier(ring_of_integers k)`
  (LABEL_TAC "gmem") THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; RING_SUB; BEAL_STAP_BOX_VAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y j i. x IN X /\ j IN J /\ i < d
              ==> basis_coordinates (integer_ring,ring_of_integers k)
                    (ring_of_int k) d w ((g:idx->idx->B->K) x y j) i =
                  basis_coordinates (integer_ring,ring_of_integers k)
                    (ring_of_int k) d w ((f:idx->B->K) x j) i -
                  beal_stap_box_entry (J:B->bool) (S:num->bool) y j i`
  (LABEL_TAC "gco") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ring_of_int (k:K ring)`; `integer_ring`; `ring_of_integers (k:K ring)`;
      `d:num`; `w:num->K`; `(g:idx->idx->B->K) x y j`;
      `beal_stap_box_val (k:K ring) (J:B->bool) d w y j`; `i:num`]
     BASIS_COORDINATES_ADD) THEN
    ASM_SIMP_TAC[BEAL_STAP_BOX_VAL; INTEGER_RING; BEAL_STAP_BOX_VAL_COORD] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS; BEAL_STAP_BOX_VAL; ring_sub; RING_ADD_ASSOC;
      RING_NEG; RING_ADD_LNEG;
      RING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. RESTRICTION (J:B->bool)
           (\j. ring_sub k ((f:idx->B->K) (ixfst z) j)
                  (beal_stap_box_val k J d w (ixsnd z) j))) =
    (\z. RESTRICTION J ((g:idx->idx->B->K) (ixfst z) (ixsnd z)))`
  SUBST1_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ixprod X (bx:idx->bool)`; `(J:B->bool) CROSS (S:num->bool)`;
    `\z. RESTRICTION (J:B->bool) ((g:idx->idx->B->K) (ixfst z) (ixsnd z))`;
    `\(y:B->K) (p:B#num).
        basis_coordinates (integer_ring,ring_of_integers (k:K ring))
          (ring_of_int k) d w (y (FST p)) (SND p)`;
    `\p:B#num. --(exp((r:B->real) (FST p)) + exp(r (FST p) + l))`;
    `\p:B#num. exp((r:B->real) (FST p)) + exp(r (FST p) + l)`]
   BEAL_STAP_LOG_RANGE_LE) THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_EQ_EMPTY;
               FINITE_CROSS] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
              FORALL_PAIR_THM; IN_CROSS; TR_BASIC_IXPAIR] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_IMP_FORALL_THM; IMP_IMP] THEN
  SIMP_TAC[RESTRICTION] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `j:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`ring_of_int (k:K ring)`; `integer_ring`;
        `ring_of_integers (k:K ring)`; `d:num`; `w:num->K`;
        `(g:idx->idx->B->K) x y j`; `(g:idx->idx->B->K) x' y' j`]
       BASIS_COORDINATES_EQ) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[BASIS_COORDINATES_OUTSIDE];
      MAP_EVERY X_GEN_TAC [`x:idx`; `y:idx`; `j:B`; `i:num`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:idx`; `j:B`; `i:num`] o check (fun th ->
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "real_abs")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`J:B->bool`; `S:num->bool`; `\j:B. (r:B->real) j + l`;
                     `y:idx`; `j:B`; `i:num`] BEAL_STAP_BOX_ENTRY) THEN
      ASM_REWRITE_TAC[beal_stap_interval; IN_ELIM_THM; int_le; int_neg_th] THEN
      ASM_SMT_TAC[REAL_OF_INT_OF_REAL; FLOOR]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SMT_TAC[BEAL_STAP_LOG_CARD_BOX; SUM_CONST; FINITE_CROSS; SUM_ADD; SUM_LE;
    IN_CROSS; BEAL_STAP_LOG_WIDEN]);;

(* ------------------------------------------------------------------------- *)
(* Reduction modulo a large integer; bounded coordinates.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_STAP_EVENTUALLY_INJ_ON_MOD_O = prove
 (`!(k:K ring) s.
        number_field k /\ FINITE s /\
        s SUBSET ring_carrier(ring_of_integers k)
        ==> eventually
             (\m. !x y. x IN s /\ y IN s /\
                        beal_residue_mod_o_map k m x =
                        beal_residue_mod_o_map k m y
                        ==> x = y)
             sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->K` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  ASSUME_TAC(REWRITE_RULE[RING_OF_INTEGERS]
   (ISPEC `ring_of_integers (k:K ring)`
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT)) THEN
  MP_TAC(ISPECL
   [`\q:(K#K)#num. abs(real_of_int
       (basis_coordinates (integer_ring,ring_of_integers (k:K ring))
          (ring_of_int k) n w (ring_sub k (FST(FST q)) (SND(FST q))) (SND q)))`;
    `((s:K->bool) CROSS s) CROSS {i:num | i < n}`]
   UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FORALL_PAIR_THM; IN_CROSS;
    IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
  X_CHOOSE_TAC `N:num` (SPEC `a:real` REAL_ARCH_SIMPLE) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `N + 1` THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:K) IN ring_carrier k /\ y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `z:K = ring_sub k x y` THEN
  SUBGOAL_THEN `(z:K) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> basis_coordinates (integer_ring,ring_of_integers (k:K ring))
              (ring_of_int k) n w z i = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(&m:int) divides
      basis_coordinates (integer_ring,ring_of_integers (k:K ring))
        (ring_of_int k) n w z i`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`integer_ring`; `ring_of_integers (k:K ring)`; `ring_of_int (k:K ring)`;
        `n:num`; `w:num->K`; `&m:int`;
        `basis_coordinates (integer_ring,ring_of_integers (k:K ring))
           (ring_of_int k) n w z`] FREE_BASIS_RING_DIVIDES) THEN
      ASM_SIMP_TAC[INTEGER_RING; IN_UNIV; INTEGER_RING_DIVIDES;
        BASIS_COORDINATES_EXPAND] THEN
      ASM_SMT_TAC[RING_OF_INT_OF_NUM; BEAL_RESIDUE_MOD_O_EQ_ZERO;
        RING_HOMOMORPHISM_SUB; BEAL_RESIDUE_MOD_O_MAP; RING_OF_INTEGERS;
        RING_SUB_REFL; ring_homomorphism];
      ALL_TAC] THEN
    ASM_SMT_TAC[INT_DIVIDES_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `z:K = ring_0 k` MP_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_int (k:K ring)`; `integer_ring`; `ring_of_integers (k:K ring)`;
      `n:num`; `w:num->K`; `z:K`; `ring_0 (k:K ring)`]
     BASIS_COORDINATES_EQ) THEN
    ASM_SMT_TAC[FUN_EQ_THM; BASIS_COORDINATES_0; RING_OF_INTEGERS; INTEGER_RING;
      BASIS_COORDINATES_OUTSIDE; RING_0];
    EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_SUB_EQ_0]]);;

let BEAL_STAP_EXISTS_BOUND = prove
 (`!(k:K ring) d w (X:D->bool) f.
        FINITE X
        ==> ?R. &0 <= R /\
                !x i. x IN X /\ i < d
                      ==> abs(real_of_int
                               (basis_coordinates
                                  (integer_ring,ring_of_integers k)
                                  (ring_of_int k) d w (f x) i))
                          <= exp R`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\p:D#num. abs(real_of_int
       (basis_coordinates (integer_ring,ring_of_integers (k:K ring))
          (ring_of_int k) d w (f (FST p)) (SND p)))`;
    `(X:D->bool) CROSS {i:num | i < d}`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FORALL_PAIR_THM; IN_CROSS;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[REAL_EXP_LE_X]);;

type_invention_error := false;;
