(* ========================================================================= *)
(* The three coordinate systems of section 4.5: in direction l = 0, 1, 2     *)
(* the first coordinate of a pair (x,y) is x, y or x + y and the second is   *)
(* y, x or y; abc_rational_from_dir r l recovers (x,y) from these            *)
(* coordinates. With the complementary coordinate and the discrepancy        *)
(* correction, abc_rational_from_dir r l maps the corrected coordinates of   *)
(* a triple back to its first two entries                                    *)
(* (ABC_RATIONAL_FROM_DIR_CORRECTED).                                        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The indices are numbers i < 2 and the directions are numbers l < 3. A   *)
(*   2 x 2 matrix over a ring r:A ring is a function num->num->A (values     *)
(*   for i, j < 2 matter; it need not be extensional), and the matrix of     *)
(*   the direction l is given by                                             *)
(*     abc_rational_from_dir r : num->num->num->A                            *)
(*   (direction first: abc_rational_from_dir r l i j); for l >= 2 it is the  *)
(*   third matrix. The matrix operations are those of Library/rmatrix.ml     *)
(*   over the index set of the i < 2, as in ABC/abc_count_statement.ml: the  *)
(*   product is rmatrix_mul, 1 is rmatrix_1, the image of a matrix under f   *)
(*   is rmatrix_map f, and a matrix is applied to a vector by rmatrix_apply  *)
(*   (RESTRICTIONs to the index set).                                        *)
(* - The complementary coordinate is abc_rational_complement_coord :         *)
(*   num->num and the discrepancy is abc_rational_discrepancy r a l for      *)
(*   a:num->A (the values a 0, a 1, a 2 matter).                             *)
(* - ABC_RATIONAL_FROM_DIR_CORRECTED (for ring homomorphisms f, g into a     *)
(*   ring t) is stated componentwise for i < 2 (the vector of the two        *)
(*   corrected coordinates is the function equal to the first at 0 and to    *)
(*   the second elsewhere, as abc_count_vec2 of                              *)
(*   ABC/abc_count_statement.ml), with the ring_homomorphism hypotheses and  *)
(*   the entries a i in the carrier.                                         *)
(* Priority: num (indices).                                                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/ringtheory.ml";;
needs "Library/rmatrix.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_rational_from_dir = new_definition
 `abc_rational_from_dir (r:A ring) (l:num) (i:num) (j:num) =
    if l = 0 then (if i = j then ring_1 r else ring_0 r)
    else if l = 1 then (if i = j then ring_0 r else ring_1 r)
    else if i = 0 /\ j = 0 then ring_1 r
    else if i = 0 then ring_neg r (ring_1 r)
    else if j = 0 then ring_0 r
    else ring_1 r`;;

let ABC_RATIONAL_DIRECTIONS_MUL2 = prove
 (`!(r:A ring) a b i j.
        i < 2 /\ j < 2 /\
        (!i j. i < 2 /\ j < 2
               ==> a i j IN ring_carrier r /\ b i j IN ring_carrier r)
        ==> rmatrix_mul r {j | j < 2} {j | j < 2} {j | j < 2} a b i j =
            ring_add r (ring_mul r (a i 0) (b 0 j))
                       (ring_mul r (a i 1) (b 1 j))`,
  ASM_SIMP_TAC[rmatrix_mul; RESTRICTION; IN_ELIM_THM; RING_SUM_LT_2; RING_MUL;
    ARITH]);;

let ABC_RATIONAL_FROM_DIR_IN = prove
 (`!(r:A ring) l i j. abc_rational_from_dir r l i j IN ring_carrier r`,
  ASM_SMT_TAC[abc_rational_from_dir; RING_0; RING_1; RING_NEG]);;

let ABC_RATIONAL_FROM_DIR_RIGHT_INVERSE = prove
 (`!(r:A ring) l.
        l < 3
        ==> ?d:num->num->A.
              (!i j. i < 2 /\ j < 2 ==> d i j IN ring_carrier r) /\
              rmatrix_mul r {j | j < 2} {j | j < 2} {j | j < 2}
                (abc_rational_from_dir r l) d =
              rmatrix_1 r {j | j < 2}`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `d = \i j. if l = 0 then (if i = j then ring_1 r else ring_0 r)
              else if l = 1 then (if i = j then ring_0 r else ring_1 r)
              else if i = 1 /\ j = 0 then ring_0 r else ring_1 (r:A ring)` THEN
  SUBGOAL_THEN `!i j. (d:num->num->A) i j IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  EXISTS_TAC `d:num->num->A` THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  ASM_CASES_TAC `i < 2` THENL
   [ALL_TAC; ASM_REWRITE_TAC[rmatrix_mul; rmatrix_1; RESTRICTION; IN_ELIM_THM]] THEN
  ASM_CASES_TAC `j < 2` THENL
   [ALL_TAC; ASM_REWRITE_TAC[rmatrix_mul; rmatrix_1; RESTRICTION; IN_ELIM_THM]] THEN
  ASM_SIMP_TAC[ABC_RATIONAL_DIRECTIONS_MUL2; ABC_RATIONAL_FROM_DIR_IN; rmatrix_1;
    RESTRICTION; IN_ELIM_THM] THEN
  EXPAND_TAC "d" THEN REWRITE_TAC[abc_rational_from_dir] THEN
  SUBGOAL_THEN `(i = 0 \/ i = 1) /\ (j = 0 \/ j = 1) /\ (l = 0 \/ l = 1 \/ l = 2)`
  MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  W(fun (asl,w) -> ACCEPT_TAC(RING_RULE w)));;

let abc_rational_complement_coord = new_definition
 `abc_rational_complement_coord (l:num) = if l = 1 then 0 else 1`;;

let abc_rational_discrepancy = new_definition
 `abc_rational_discrepancy (r:A ring) (a:num->A) (l:num) =
    if l = 2 then ring_sub r (ring_add r (a 0) (a 1)) (a 2) else ring_0 r`;;

let ABC_RATIONAL_FROM_DIR_CORRECTED = prove
 (`!(r:A ring) (r':B ring) (t:C ring) (f:A->C) (g:B->C) (a:num->B) l i.
        ring_homomorphism(r,t) f /\ ring_homomorphism(r',t) g /\
        (!j. j < 3 ==> a j IN ring_carrier r') /\ l < 3 /\ i < 2
        ==> rmatrix_apply t {j | j < 2} {j | j < 2}
              (rmatrix_map f {j | j < 2} {j | j < 2}
                 (abc_rational_from_dir r l))
              (\j. if j = 0
                   then ring_add t (g (a l))
                                   (g (abc_rational_discrepancy r' a l))
                   else g (a (abc_rational_complement_coord l))) i =
            g (a i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abc_rational_discrepancy r' (a:num->B) l IN ring_carrier r'`
  ASSUME_TAC THENL
   [REWRITE_TAC[abc_rational_discrepancy] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_SUB; RING_ADD; ARITH];
    ALL_TAC] THEN
  ABBREV_TAC
   `v = \j. if j = 0
            then ring_add t (g (a l)) (g (abc_rational_discrepancy r' a l))
            else (g:B->C) (a (abc_rational_complement_coord l))` THEN
  SUBGOAL_THEN `!j. (v:num->C) j IN ring_carrier t` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ADD; RING_HOMOMORPHISM_IN_CARRIER;
      abc_rational_complement_coord];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rmatrix_apply; RESTRICTION; IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`t:C ring`;
    `\j. ring_mul t (rmatrix_map (f:A->C) {j | j < 2} {j | j < 2}
                       (abc_rational_from_dir r l) i j) ((v:num->C) j)`]
   RING_SUM_LT_2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_REWRITE_TAC[rmatrix_map; RESTRICTION; IN_ELIM_THM; ARITH] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; ABC_RATIONAL_FROM_DIR_IN];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[rmatrix_map; RESTRICTION; IN_ELIM_THM; ARITH] THEN
  EXPAND_TAC "v" THEN REWRITE_TAC[ARITH_EQ] THEN
  SUBGOAL_THEN `(i = 0 \/ i = 1) /\ (l = 0 \/ l = 1 \/ l = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[abc_rational_from_dir; abc_rational_discrepancy;
                  abc_rational_complement_coord; ARITH_EQ] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH; ARITH_RULE `j < 3 <=> j = 0 \/ j = 1 \/ j = 2`;
                 TAUT `(p \/ q \/ r ==> s) <=> (p ==> s) /\ (q ==> s) /\ (r ==> s)`;
                 FORALL_AND_THM; FORALL_UNWIND_THM2]) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
               RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_1; RING_ADD] THEN
  W(fun (asl,w) ->
      let th = RING_RULE w in
      if aconv (concl th) w then ACCEPT_TAC th
      else (MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
            TRY(MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER) THEN
            ASM_SMT_TAC[])));;
