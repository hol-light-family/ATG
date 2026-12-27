(* ========================================================================= *)
(* Peeling the clock correction. Free knowledge propagates through a run of  *)
(* the correction formula over the residue ring at full precision: on its    *)
(* cell a component is recovered from the total and the other components; a  *)
(* fast pad block even creates knowledge; so the end-cell sum of the         *)
(* correction is freely readable on the positive horizontal profile          *)
(* (RH_CLOCK_PEEL_GEOM_PEEL_TRACE).                                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The geometry is rh_clock_peel_geom p u c ins time ends h of            *)
(*    RH/rh_clock_peel_geometry.ml (cell set c, the end cells a set ends     *)
(*    with ends SUBSET c).                                                   *)
(*  - Views and knowledge: RH/rh_read_certificates.ml. The labels are the    *)
(*    carrier of V:(real^2)view; signals with values modulo q^n are          *)
(*    functions idx->int, and knowledge is rh_view_knows V q G x f with the  *)
(*    value group G = ring_additive_group (integer_mod_ring (q EXP n))       *)
(*    (equal to integer_mod_group (q EXP n),                                 *)
(*    RING_ADDITIVE_GROUP_INTEGER_MOD_RING).                                 *)
(*  - Runs and traces: RH/rh_clock_integer_run.ml over the ring of signals   *)
(*    product_ring (rh_view_carrier V) (\y. integer_mod_ring (q EXP n)); the *)
(*    hold predicate of cell i is knowledge on the wall w i. The operands of *)
(*    the letters are operand:rh_clock_letter->idx->int; the formula ex uses *)
(*    cells of c and letters of the alphabet:                                *)
(*    rh_clock_formula_over c (rh_clock_letters B) ex                        *)
(*    (RH/rh_clock_formula_api.ml).                                          *)
(*  - RH_CLOCK_PEEL_GEOM_PEEL_TRACE assumes ~(rh_clock_params_q p = 0) and   *)
(*    FINITE c; the first coordinate of P is P$1.                            *)
(*  - The lemmas RH_CLOCK_PEEL_COMPONENT, RH_CLOCK_PEEL_MUL_PAD and          *)
(*    RH_CLOCK_PEEL_RUN_FREE are internal.                                   *)
(*  - The hypotheses on cells are for cells in c; the knowledge of the       *)
(*    operands on u is assumed for the letters of the alphabet, and that of  *)
(*    the pads for j < B.                                                    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_peel_geometry.ml";;
needs "RH/rh_clock_integer_run.ml";;
needs "RH/rh_clock_window_api.ml";;
needs "RH/rh_read_certificates.ml";;
needs "RH/rh_clock_formula_api.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: knowledge of the pointwise operations of the signal      *)
(* ring, the component recovery (RH_CLOCK_PEEL_COMPONENT), the pad block     *)
(* (RH_CLOCK_PEEL_MUL_PAD), the carrier of a run and the propagation of free *)
(* knowledge (RH_CLOCK_PEEL_RUN_FREE).                                       *)
(* ------------------------------------------------------------------------- *)

let RH_CLOCK_PEEL_KNOWS_ADD = prove
 (`!(V:(real^2)view) q (R:A ring) a b (f:real^2->real).
        rh_view_knows V q (ring_additive_group R) a f /\
        rh_view_knows V q (ring_additive_group R) b f
        ==> rh_view_knows V q (ring_additive_group R)
              (ring_add (product_ring (rh_view_carrier V) (\v. R)) a b) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC `\e. group_mul (ring_additive_group (R:A ring))
                            ((a:idx->A) e) (b e)` THEN
  ASM_SIMP_TAC[RH_VIEW_KNOWS_ADD; PRODUCT_RING; RESTRICTION;
    RING_ADDITIVE_GROUP]);;

let RH_CLOCK_PEEL_KNOWS_ZERO = prove
 (`!(V:(real^2)view) q (R:A ring) (f:real^2->real).
        rh_view_knows V q (ring_additive_group R)
          (ring_0 (product_ring (rh_view_carrier V) (\v. R))) f`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC `\e:idx. group_id (ring_additive_group (R:A ring))` THEN
  ASM_SIMP_TAC[RH_VIEW_KNOWS_ZERO; ABELIAN_RING_ADDITIVE_GROUP; PRODUCT_RING;
    RESTRICTION; RING_ADDITIVE_GROUP]);;

let RH_CLOCK_PEEL_KNOWS_OFINT_MUL = prove
 (`!(V:(real^2)view) q (R:A ring) a (f:real^2->real) z.
        FINITE (ring_carrier R) /\
        rh_view_knows V q (ring_additive_group R) a f
        ==> rh_view_knows V q (ring_additive_group R)
              (ring_mul (product_ring (rh_view_carrier V) (\v. R))
                 (ring_of_int (product_ring (rh_view_carrier V) (\v. R)) z)
                 a) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC `\e. ring_mul (R:A ring) (ring_of_int R z) ((a:idx->A) e)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_KNOWS_CONST_MUL THEN ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\v:idx. (R:A ring)`; `rh_view_carrier (V:(real^2)view)`;
                 `e:idx`] RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:int` o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  ASM_SIMP_TAC[PRODUCT_RING; RESTRICTION]);;

let RH_CLOCK_PEEL_KNOWS_MUL = prove
 (`!(V:(real^2)view) q (R:A ring) a b (f:real^2->real) g h.
        FINITE (ring_carrier R) /\
        rh_view_knows V q (ring_additive_group R) a f /\
        rh_view_knows V q (ring_additive_group R) b g /\
        (!P Q. h (P + Q) <= f P + g Q)
        ==> rh_view_knows V q (ring_additive_group R)
              (ring_mul (product_ring (rh_view_carrier V) (\v. R)) a b) h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC `\e. ring_mul (R:A ring) ((a:idx->A) e) (b e)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_KNOWS_MUL];
    SIMP_TAC[PRODUCT_RING; RESTRICTION]]);;

let RH_CLOCK_PEEL_KNOWS_SUM = prove
 (`!(V:(real^2)view) q (R:A ring) (s:C->bool) z (f:real^2->real).
        FINITE s /\
        (!i. i IN s
             ==> z i IN ring_carrier (product_ring (rh_view_carrier V) (\v. R))) /\
        (!i. i IN s ==> rh_view_knows V q (ring_additive_group R) (z i) f)
        ==> rh_view_knows V q (ring_additive_group R)
              (ring_sum (product_ring (rh_view_carrier V) (\v. R)) s z) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC `\e. group_sum (ring_additive_group (R:A ring)) s
                            (\i. (z:C->idx->A) i e)` THEN
  ASM_SIMP_TAC[RH_VIEW_KNOWS_SUM; ABELIAN_RING_ADDITIVE_GROUP;
    RING_SUM_PRODUCT_RING; RESTRICTION; GROUP_SUM_RING_ADDITIVE_GROUP]);;

let RH_CLOCK_PEEL_COMPONENT = prove
 (`!(V:(real^2)view) q n (R:A ring) (c:C->bool) ins (w:C->real^2->real) h
    y ys f i Z.
        ring_additive_group R isomorphic_group integer_mod_group (q EXP n) /\
        FINITE c /\ i IN c /\
        rh_clock_is_split (product_ring (rh_view_carrier V) (\v. R)) c
          (\i x. rh_view_knows V q (ring_additive_group R) x (w i)) y ys /\
        rh_view_knows V q (ring_additive_group R) y f /\
        (!P. P IN ins i ==> h P <= f P) /\
        (!j P. j IN c /\ ~(P IN ins j) ==> Z * norm P <= w j P) /\
        (!P. h P <= Z * norm P) /\
        (!j l P. j IN c /\ l IN c /\ P IN ins j /\ P IN ins l ==> j = l)
        ==> rh_view_knows V q (ring_additive_group R) (ys i) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_clock_is_split] THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_RECOVER THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `c:C->bool`; `w:C->real^2->real`; `f:real^2->real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN EXISTS_TAC `y:idx->A` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_SUM_PRODUCT_RING; RESTRICTION;
                 GROUP_SUM_RING_ADDITIVE_GROUP];
    ASM_SMT_TAC[]]);;

let RH_CLOCK_PEEL_MUL_PAD = prove
 (`!p u (c:C->bool) ins time ends h (w:C->real^2->real) (V:(real^2)view) q n
    (R:A ring) src dst x a.
        rh_clock_peel_geom p u c ins time ends h /\
        (!i P. i IN c /\ ~(P IN ins i)
               ==> rh_clock_params_z p * norm P <= w i P) /\
        (!i P. i IN c ==> &0 <= w i P) /\
        FINITE (ring_carrier R) /\
        ring_additive_group R isomorphic_group integer_mod_group (q EXP n) /\
        src IN c /\ dst IN c /\
        rh_clock_params_a p <= time dst - time src /\
        rh_view_knows V q (ring_additive_group R) x (w src) /\
        rh_view_knows V q (ring_additive_group R) a u /\
        rh_view_knows V q (ring_additive_group R) a
          (\Q. rh_clock_params_v p * Q$1)
        ==> rh_view_knows V q (ring_additive_group R)
              (ring_mul (product_ring (rh_view_carrier V) (\v. R)) a x)
              (\P. if P IN ins dst then h P else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_peel_geom]) THEN
  MATCH_MP_TAC RH_VIEW_KNOWS_CONGR THEN
  EXISTS_TAC `ring_mul (product_ring (rh_view_carrier (V:(real^2)view))
                                     (\v. (R:A ring)))
                       (x:idx->A) a` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_CLOCK_PEEL_KNOWS_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`(w:C->real^2->real) src`;
      `\Q. max ((u:real^2->real) Q) (rh_clock_params_v p * (Q:real^2)$1)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_VIEW_KNOWS_SUP];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `e:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION] THEN ASM_SMT_TAC[RING_MUL_SYM;
      RH_VIEW_KNOWS_IN_CARRIER; RING_ADDITIVE_GROUP]]);;

let RH_CLOCK_PEEL_RUN_CARRIER = prove
 (`!(k:R ring) (c:C->bool) hold (letters:L->R) e x y.
        rh_clock_run k c hold letters e x y
        ==> (!i. i IN c ==> x i IN ring_carrier k)
            ==> !i. i IN c ==> y i IN ring_carrier k`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC rh_clock_run_INDUCT THEN
  ASM_SMT_TAC[RING_MUL; RING_OF_INT; rh_clock_is_split; RING_0; RING_ADD]);;

let RH_CLOCK_PEEL_RUN_FREE = prove
 (`!p u (c:C->bool) ins time ends h (w:C->real^2->real) (V:(real^2)view) q n
    (R:A ring) (operand:rh_clock_letter->idx->A).
        rh_clock_peel_geom p u c ins time ends h /\
        (!i P. i IN c /\ ~(P IN ins i)
               ==> rh_clock_params_z p * norm P <= w i P) /\
        (!i j P. i IN c /\ j IN c /\ P IN ins i /\ P IN ins j ==> i = j) /\
        (!i P. i IN c ==> &0 <= w i P) /\
        FINITE c /\ FINITE (ring_carrier R) /\
        ring_additive_group R isomorphic_group integer_mod_group (q EXP n) /\
        (!l. l IN rh_clock_letters (rh_clock_params_big_b p)
             ==> rh_view_knows V q (ring_additive_group R) (operand l) u) /\
        (!j. j < rh_clock_params_big_b p
             ==> rh_view_knows V q (ring_additive_group R)
                   (operand (rh_clock_letter_pad j))
                   (\Q. rh_clock_params_v p * Q$1))
        ==> !e x y.
              rh_clock_run (product_ring (rh_view_carrier V) (\v. R)) c
                (\i x. rh_view_knows V q (ring_additive_group R) x (w i))
                operand e x y
              ==> rh_clock_formula_over c
                    (rh_clock_letters (rh_clock_params_big_b p)) e /\
                  (!i. i IN c
                       ==> x i IN ring_carrier
                                  (product_ring (rh_view_carrier V) (\v. R))) /\
                  (!i. i IN c
                       ==> rh_view_knows V q (ring_additive_group R)
                             (x i) (w i)) /\
                  ((!i. i IN c
                        ==> rh_view_knows V q (ring_additive_group R)
                              (x i) h) \/
                   rh_clock_expr_forces
                     (\dst src l. rh_clock_letter_is_pad l /\
                                  rh_clock_params_a p <= time dst - time src)
                     e)
                  ==> !i. i IN c
                          ==> rh_view_knows V q (ring_additive_group R)
                                (y i) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_peel_geom]) THEN
  MATCH_MP_TAC RH_CLOCK_RUN_STRONG_INDUCT THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_TAC THEN
    REWRITE_TAC[rh_clock_formula_over; rh_clock_expr_forces] THEN
    STRIP_TAC THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THENL
     [MATCH_MP_TAC RH_CLOCK_PEEL_KNOWS_OFINT_MUL THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[COND_ID; GSYM(CONJUNCT1 RING_OF_INT_CLAUSES); RING_MUL_LZERO;
        RH_CLOCK_PEEL_KNOWS_ZERO]];
    STRIP_TAC THEN
    REWRITE_TAC[rh_clock_formula_over; rh_clock_expr_forces] THEN
    STRIP_TAC THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RH_CLOCK_PEEL_KNOWS_ZERO] THENL
     [MATCH_MP_TAC RH_CLOCK_PEEL_COMPONENT THEN MAP_EVERY EXISTS_TAC [`n:num`;
        `c:C->bool`; `ins:C->real^2->bool`; `w:C->real^2->real`;
        `ring_mul (product_ring (rh_view_carrier (V:(real^2)view)) (\v. (R:A
        ring))) ((operand:rh_clock_letter->idx->A) l) (x(src:C))`;
        `h:real^2->real`; `rh_clock_params_z p`] THEN
      ASM_REWRITE_TAC[REAL_LE_REFL] THEN
      MATCH_MP_TAC RH_CLOCK_PEEL_KNOWS_MUL THEN
      ASM_SMT_TAC[];
      UNDISCH_TAC `rh_clock_letter_is_pad l` THEN
      REWRITE_TAC[rh_clock_letter_is_pad] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
      SUBGOAL_THEN `j < rh_clock_params_big_b p` ASSUME_TAC THENL
       [ASM_SMT_TAC[rh_clock_letters];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`V:(real^2)view`; `q:num`; `n:num`; `R:A ring`; `c:C->bool`;
        `ins:C->real^2->bool`; `w:C->real^2->real`; `h:real^2->real`;
        `ring_mul (product_ring (rh_view_carrier (V:(real^2)view))
                                (\v. (R:A ring)))
                  ((operand:rh_clock_letter->idx->A) (rh_clock_letter_pad j))
                  (x(src:C))`;
        `ys:C->idx->A`;
        `\P:real^2. if P IN ins (dst:C) then (h:real^2->real) P else &0`;
        `dst:C`; `rh_clock_params_z p`] RH_CLOCK_PEEL_COMPONENT) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ALL_TAC; SIMP_TAC[]] THEN
      CONJ_TAC THENL [ALL_TAC; SIMP_TAC[REAL_LE_REFL]] THEN
      MATCH_MP_TAC RH_CLOCK_PEEL_MUL_PAD THEN
      MAP_EVERY EXISTS_TAC
       [`p:rh_clock_params`; `u:real^2->real`; `c:C->bool`; `time:C->real`;
        `ends:C->bool`;
        `w:C->real^2->real`; `n:num`; `src:C`] THEN
      ASM_SIMP_TAC[]];
    STRIP_TAC THEN
    REWRITE_TAC[rh_clock_formula_over; rh_clock_expr_forces] THEN
    ASM_SMT_TAC[RH_CLOCK_PEEL_KNOWS_ADD];
    STRIP_TAC THEN
    REWRITE_TAC[rh_clock_formula_over; rh_clock_expr_forces] THEN
    STRIP_TAC THEN
    (SUBGOAL_THEN
      `(!i. i IN c ==> (y:C->idx->A) i IN
                       ring_carrier (product_ring (rh_view_carrier V) (\v. R))) /\
       (!i. i IN c ==> rh_view_knows V q (ring_additive_group R) (y i) (w i))`
     STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL
        [ASM_SMT_TAC[RH_CLOCK_PEEL_RUN_CARRIER];
         FIRST_ASSUM(MP_TAC o MATCH_MP RH_CLOCK_RUN_HELD_LEMMA o
           check ((=) `y:C->idx->A` o rand o concl)) THEN
         ASM_SIMP_TAC[RH_CLOCK_PEEL_KNOWS_ZERO; RH_CLOCK_PEEL_KNOWS_ADD;
           RH_CLOCK_PEEL_KNOWS_OFINT_MUL]];
       ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
     ASM_REWRITE_TAC[] THEN SMT_TAC[])]);;

let RH_CLOCK_PEEL_GEOM_PEEL_TRACE = prove
 (`!p u (c:C->bool) ins time ends h (w:C->real^2->real) (V:(real^2)view) n
    (operand:rh_clock_letter->idx->int) (ex:(C,rh_clock_letter)rh_clock_expr)
    anc r.
        rh_clock_peel_geom p u c ins time ends h /\
        (!i P. i IN c /\ ~(P IN ins i)
               ==> rh_clock_params_z p * norm P <= w i P) /\
        (!i j P. i IN c /\ j IN c /\ P IN ins i /\ P IN ins j ==> i = j) /\
        ~(rh_clock_params_q p = 0) /\
        (!i P. i IN c ==> &0 <= w i P) /\
        FINITE c /\ ends SUBSET c /\
        (!l. l IN rh_clock_letters (rh_clock_params_big_b p)
             ==> rh_view_knows V (rh_clock_params_q p)
                   (ring_additive_group
                      (integer_mod_ring (rh_clock_params_q p EXP n)))
                   (operand l) u) /\
        (!j. j < rh_clock_params_big_b p
             ==> rh_view_knows V (rh_clock_params_q p)
                   (ring_additive_group
                      (integer_mod_ring (rh_clock_params_q p EXP n)))
                   (operand (rh_clock_letter_pad j))
                   (\Q. rh_clock_params_v p * Q$1)) /\
        (!P:real^2. P$1 <= rh_clock_params_z p * norm P) /\
        rh_clock_formula_over c (rh_clock_letters (rh_clock_params_big_b p))
          ex /\
        rh_clock_expr_forces
          (\dst src l. rh_clock_letter_is_pad l /\
                       rh_clock_params_a p <= time dst - time src) ex /\
        rh_clock_trace
          (product_ring (rh_view_carrier V)
             (\y. integer_mod_ring (rh_clock_params_q p EXP n)))
          c
          (\i x. rh_view_knows V (rh_clock_params_q p)
                   (ring_additive_group
                      (integer_mod_ring (rh_clock_params_q p EXP n)))
                   x (w i))
          operand anc ex ends r
        ==> rh_view_knows V (rh_clock_params_q p)
              (ring_additive_group
                 (integer_mod_ring (rh_clock_params_q p EXP n)))
              r (\P. max (P$1) (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_clock_peel_geom]) THEN
  ABBREV_TAC `R = integer_mod_ring (rh_clock_params_q p EXP n)` THEN
  SUBGOAL_THEN
   `FINITE (ring_carrier (R:int ring)) /\
    ring_additive_group R isomorphic_group
    integer_mod_group (rh_clock_params_q p EXP n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_INTEGER_MOD_RING; RING_ADDITIVE_GROUP_INTEGER_MOD_RING;
     ISOMORPHIC_GROUP_REFL; EXP_EQ_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_clock_trace]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:C->idx->int`
    (X_CHOOSE_THEN `z0:C->idx->int` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[] o
    GEN_REWRITE_RULE I [rh_clock_is_split]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_CLOCK_PEEL_RUN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_CLOCK_RUN_HELD_LEMMA) THEN
  REWRITE_TAC[RH_CLOCK_PEEL_KNOWS_ZERO] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_CLOCK_PEEL_KNOWS_ADD; RH_CLOCK_PEEL_KNOWS_OFINT_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:rh_clock_params`; `u:real^2->real`; `c:C->bool`;
                 `ins:C->real^2->bool`; `time:C->real`; `ends:C->bool`;
                 `h:real^2->real`; `w:C->real^2->real`; `V:(real^2)view`;
                 `rh_clock_params_q p`; `n:num`; `R:int ring`;
                 `operand:rh_clock_letter->idx->int`]
    RH_CLOCK_PEEL_RUN_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ex:(C,rh_clock_letter)rh_clock_expr`;
                             `x0:C->idx->int`; `z0:C->idx->int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_CLOCK_PEEL_KNOWS_SUM THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET];
    ASM SET_TAC[];
    X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:C) IN c` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RH_VIEW_KNOWS_WEAKEN_POS THEN
    EXISTS_TAC `\P:real^2. max ((h:real^2->real) P) ((w:C->real^2->real) i P)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_VIEW_KNOWS_SUP; ETA_AX];
      ALL_TAC] THEN
    ASM_SMT_TAC[]]);;
