(* ========================================================================= *)
(* The Cauchy-Binet formula for determinants over a commutative ring.        *)
(*                                                                           *)
(* For an array a with rows indexed by a finite set s and columns by a       *)
(* finite set t, and an array b with rows indexed by t and columns by s,     *)
(* the determinant of the product a b (indexed by s) is the sum, over the    *)
(* subsets u of t with as many elements as s, of the products of the two     *)
(* minors on u:                                                              *)
(*                                                                           *)
(*   det(a b) = sum_u det(a with columns in u) det(b with rows in u).        *)
(*                                                                           *)
(* The determinants are ring_det of Library/ring_det.ml, over an index set   *)
(* of any type, so to speak of the minors on u the elements of u have to be  *)
(* numbered by s. The file defines                                           *)
(*                                                                           *)
(*   rmatrix_enum s u                                                        *)
(*                                                                           *)
(* a chosen bijection from s onto a set u with CARD s elements               *)
(* (RMATRIX_ENUM, RMATRIX_ENUM_IMAGE), and proves:                           *)
(*                                                                           *)
(*  - RING_DET_CAUCHY_BINET_ENUM: the formula for arrays (functions of two   *)
(*    indices, with entries in the ring on the index sets), where the        *)
(*    elements of each subset u are numbered by any family h of injections   *)
(*    of s into u.                                                           *)
(*  - RING_DET_CAUCHY_BINET_SUBSETS: the same with the chosen bijections     *)
(*    rmatrix_enum s u, so without a hypothesis on a numbering.              *)
(*  - RING_DET_RMATRIX_MUL_CAUCHY_BINET: the formula for matrices over       *)
(*    index sets, a in rmatrix r s t and b in rmatrix r t s, with the        *)
(*    product rmatrix_mul and the minors as rmatrix_reindex of               *)
(*    Library/rmatrix.ml.                                                    *)
(*  - RING_DET_RMATRIX_MUL_LOW_RANK: if t has fewer elements than s, the     *)
(*    determinant of the product is zero.                                    *)
(*                                                                           *)
(* No order on the index sets is used: where a text sums over the            *)
(* increasing maps of {1,...,h} into {1,...,N}, the sum here is over the     *)
(* subsets, each with a numbering, and the formula holds for any choice of   *)
(* the numberings.                                                           *)
(*                                                                           *)
(* Proof: by multilinearity in the rows (RING_DET_MULTILINEAR and            *)
(* RING_DET_ROWS_MUL) the determinant of the product is the sum, over all    *)
(* maps m of s into t, of the product of the a(i,m i) times the determinant  *)
(* of the rows m i of b. The maps that are not injective contribute zero     *)
(* (two equal rows). The injective ones are grouped by their image u; those  *)
(* with image u are the numbering of u composed with the permutations of s,  *)
(* and their sum is the minor of a on u times the minor of b on u.           *)
(* ========================================================================= *)

needs "Library/rmatrix.ml";;

(* The file is written under prioritize_num; the interface of the caller is  *)
(* saved here and restored at the end.                                       *)

let rmatrix_cauchy_binet_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A chosen bijection from an index set s onto a set u of the same size.     *)
(* ------------------------------------------------------------------------- *)

let rmatrix_enum = new_definition
 `rmatrix_enum (s:K->bool) (u:L->bool) =
        @e:K->L. (!i. i IN s ==> e i IN u) /\
                 (!y. y IN u ==> ?i. i IN s /\ e i = y) /\
                 (!i j. i IN s /\ j IN s /\ e i = e j ==> i = j)`;;

let RMATRIX_ENUM = prove
 (`!(s:K->bool) (u:L->bool).
        FINITE s /\ u HAS_SIZE CARD s
        ==> (!i. i IN s ==> rmatrix_enum s u i IN u) /\
            (!y. y IN u ==> ?i. i IN s /\ rmatrix_enum s u i = y) /\
            (!i j. i IN s /\ j IN s /\
                   rmatrix_enum s u i = rmatrix_enum s u j
                   ==> i = j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  REWRITE_TAC[rmatrix_enum] THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC CARD_EQ_BIJECTION THEN ASM_REWRITE_TAC[]);;

let RMATRIX_ENUM_IMAGE = prove
 (`!(s:K->bool) (u:L->bool).
        FINITE s /\ u HAS_SIZE CARD s ==> IMAGE (rmatrix_enum s u) s = u`,
  ASM_SMT_TAC[RMATRIX_ENUM; IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The Cauchy-Binet formula for arrays: the determinant of a product of a    *)
(* d by n array and an n by d array is the sum, over the subsets u of n of   *)
(* the size of d, of the products of the minors of the two arrays on u.      *)
(* The elements of u are numbered by d through any family h of injections.   *)
(* ------------------------------------------------------------------------- *)

let RING_DET_CAUCHY_BINET_ENUM = prove
 (`!(r:B ring) (d:A->bool) (n:C->bool) (a:A->C->B) (b:C->A->B)
    (h:(C->bool)->A->C).
        FINITE d /\ FINITE n /\
        (!i k. i IN d /\ k IN n ==> a i k IN ring_carrier r) /\
        (!k j. k IN n /\ j IN d ==> b k j IN ring_carrier r) /\
        (!u. u SUBSET n /\ u HAS_SIZE CARD d
             ==> (!i. i IN d ==> h u i IN u) /\
                 (!i j. i IN d /\ j IN d /\ h u i = h u j ==> i = j))
        ==> ring_det r d
              (\i j. ring_sum r n (\k. ring_mul r (a i k) (b k j))) =
            ring_sum r {u | u SUBSET n /\ u HAS_SIZE CARD d}
              (\u. ring_mul r (ring_det r d (\i j. a i (h u j)))
                              (ring_det r d (\i j. b (h u i) j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. u SUBSET (n:C->bool) /\ u HAS_SIZE CARD(d:A->bool)
        ==> IMAGE ((h:(C->bool)->A->C) u) d = u`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `u:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM SET_TAC[]; MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:B ring`; `d:A->bool`; `\i:A. (n:C->bool)`;
    `\i j. ring_sum r n (\k. ring_mul r ((a:A->C->B) i k) ((b:C->A->B) k j))`;
    `\i k j. ring_mul r ((a:A->C->B) i k) ((b:C->A->B) k j)`]
   RING_DET_MULTILINEAR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC
   `G = \mu:A->C. ring_mul r (ring_product r d (\i. (a:A->C->B) i (mu i)))
                    (ring_det r d (\i j. (b:C->A->B) (mu i) j))` THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (cartesian_product d (\i:A. (n:C->bool))) (G:(A->C)->B)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; IN_CARTESIAN_PRODUCT; RING_DET_ROWS_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `J = {mu | mu IN cartesian_product d (\i:A. (n:C->bool)) /\
              !x y. x IN d /\ y IN d /\ mu x = mu y ==> x = y}` THEN
  TRANS_TAC EQ_TRANS `ring_sum r J (G:(A->C)->B)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_SUPERSET; RING_DET_IDENTICAL_ROWS; RING_MUL_RZERO;
      RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(J:(A->C)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `cartesian_product d (\i:A. (n:C->bool))` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT; FINITE_RESTRICT];
      EXPAND_TAC "J" THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:B ring`; `\mu:A->C. IMAGE mu d`; `G:(A->C)->B`;
                 `J:(A->C)->bool`] RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\mu:A->C. IMAGE mu d) J =
    {u | u SUBSET (n:C->bool) /\ u HAS_SIZE CARD(d:A->bool)}`
  SUBST1_TAC THENL
   [EXPAND_TAC "J" THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `u:C->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `mu:A->C` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM SET_TAC[];
        MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[HAS_SIZE]];
      STRIP_TAC THEN
      EXISTS_TAC `RESTRICTION d ((h:(C->bool)->A->C) u)` THEN
      ASM_SMT_TAC[IN_IMAGE; RESTRICTION_DEFINED; IN;
        RESTRICTION_IN_EXTENSIONAL]];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:C->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE ((h:(C->bool)->A->C) u) d = u /\ (!i. i IN d ==> h u i IN u) /\
    (!i j. i IN d /\ j IN d /\ h u i = h u j ==> i = j)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (IMAGE (\p. RESTRICTION d (\i. (h:(C->bool)->A->C) u (p i)))
                      {p | p permutes (d:A->bool)}) (G:(A->C)->B)` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "J" THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `mu:A->C` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN
       `!x:A. x IN d ==> ?j. j IN d /\ (h:(C->bool)->A->C) u j = mu x`
      MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
      REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `q:A->A` THEN DISCH_TAC THEN
      EXISTS_TAC `\x:A. if x IN d then (q:A->A) x else x` THEN
      ASM_SMT_TAC[RESTRICTION_UNIQUE; PERMUTES_FINITE_INJECTIVE];
      DISCH_THEN(X_CHOOSE_THEN `p:A->A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      SIMP_TAC[RESTRICTION] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[PERMUTES_IN_IMAGE];
        ASM_SMT_TAC[PERMUTES_IN_IMAGE; PERMUTES_INJECTIVE];
        FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        MATCH_MP_TAC SUBSET_ANTISYM THEN
        SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION; FUN_IN_IMAGE;
          PERMUTES_IN_IMAGE; ASSUME `(p:A->A) permutes d`] THEN
        REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[PERMUTES_SURJECTIVE;
          PERMUTES_IN_IMAGE; RESTRICTION_DEFINED]]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:A->A`; `q:A->A`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN d` THENL
     [ASM_SMT_TAC[RESTRICTION; PERMUTES_IN_IMAGE];
      ASM_SMT_TAC[permutes]];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {p | p permutes (d:A->bool)}
      (\p. ring_mul r
             (ring_mul r (ring_sign r p)
                (ring_product r d (\i. (a:A->C->B) i
                   ((h:(C->bool)->A->C) u (p i)))))
             (ring_det r d (\i j. (b:C->A->B) (h u i) j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:A->A` THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN EXPAND_TAC "G" THEN
    SUBGOAL_THEN
     `ring_product r d (\i. (a:A->C->B) i
        (RESTRICTION d (\i. (h:(C->bool)->A->C) u (p i)) i)) =
      ring_product r d (\i. a i (h u (p i))) /\
      ring_det r d (\i j. (b:C->A->B)
        (RESTRICTION d (\i. (h:(C->bool)->A->C) u (p i)) i) j) =
      ring_det r d (\i j. b (h u (p i)) j)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SMT_TAC[RING_PRODUCT_EQ; RING_DET_EQ; RESTRICTION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:B ring`; `d:A->bool`;
                   `\i j. (b:C->A->B) ((h:(C->bool)->A->C) u i) j`; `p:A->A`]
      RING_DET_PERMUTE_ROWS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r x (ring_mul r y z) = ring_mul r (ring_mul r y x) (z:B)`) THEN
    REWRITE_TAC[RING_PRODUCT; RING_SIGN; RING_DET];
    ASM_SMT_TAC[RING_SUM_RMUL; FINITE_PERMUTATIONS; RING_MUL; RING_SIGN;
      RING_PRODUCT; RING_DET; ring_det]]);;

(* ------------------------------------------------------------------------- *)
(* The same with the chosen numbering rmatrix_enum d u.                      *)
(* ------------------------------------------------------------------------- *)

let RING_DET_CAUCHY_BINET_SUBSETS = prove
 (`!(r:B ring) (s:K->bool) (t:L->bool) (a:K->L->B) (b:L->K->B).
        FINITE s /\ FINITE t /\
        (!i k. i IN s /\ k IN t ==> a i k IN ring_carrier r) /\
        (!k j. k IN t /\ j IN s ==> b k j IN ring_carrier r)
        ==> ring_det r s
              (\i j. ring_sum r t (\k. ring_mul r (a i k) (b k j))) =
            ring_sum r {u | u SUBSET t /\ u HAS_SIZE CARD s}
              (\u. ring_mul r
                     (ring_det r s (\i j. a i (rmatrix_enum s u j)))
                     (ring_det r s (\i j. b (rmatrix_enum s u i) j)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_DET_CAUCHY_BINET_ENUM THEN
  ASM_SMT_TAC[RMATRIX_ENUM]);;

(* ------------------------------------------------------------------------- *)
(* The formula for matrices over index sets: the minors are the determinants *)
(* of the matrices reindexed along the numbering of u.                       *)
(* ------------------------------------------------------------------------- *)

let RING_DET_RMATRIX_MUL_CAUCHY_BINET = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a b.
        FINITE s /\ FINITE t /\ a IN rmatrix r s t /\ b IN rmatrix r t s
        ==> ring_det r s (rmatrix_mul r s t s a b) =
            ring_sum r {u | u SUBSET t /\ u HAS_SIZE CARD s}
              (\u. ring_mul r
                     (ring_det r s
                        (rmatrix_reindex (\i. i) (rmatrix_enum s u) s s a))
                     (ring_det r s
                        (rmatrix_reindex (rmatrix_enum s u) (\j. j) s s
                           b)))`,
  REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS `ring_det (r:A ring) (s:K->bool) (\i
    j. ring_sum r (t:L->bool) (\k. ring_mul r ((a:K->L->A) i k) ((b:L->K->A) k
    j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN SIMP_TAC[RMATRIX_MUL_COMPONENT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DET_CAUCHY_BINET_SUBSETS; RMATRIX_ENTRY] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:L->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN BINOP_TAC THEN MATCH_MP_TAC RING_DET_EQ THEN
  SIMP_TAC[RMATRIX_REINDEX_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* If t is smaller than s there are no such subsets: the determinant of the  *)
(* product is zero.                                                          *)
(* ------------------------------------------------------------------------- *)

let RING_DET_RMATRIX_MUL_LOW_RANK = prove
 (`!(r:A ring) (s:K->bool) (t:L->bool) a b.
        FINITE s /\ FINITE t /\ CARD t < CARD s /\
        a IN rmatrix r s t /\ b IN rmatrix r t s
        ==> ring_det r s (rmatrix_mul r s t s a b) = ring_0 r`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_DET_RMATRIX_MUL_CAUCHY_BINET] THEN
  SUBGOAL_THEN
   `{u:L->bool | u SUBSET t /\ u HAS_SIZE CARD(s:K->bool)} = {}`
   (fun th -> REWRITE_TAC[th; RING_SUM_CLAUSES]) THEN
  ASM_SMT_TAC[HAS_SIZE; CARD_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the caller.                                      *)
(* ------------------------------------------------------------------------- *)

the_interface := rmatrix_cauchy_binet_interface;;
