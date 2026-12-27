(* ========================================================================= *)
(* Beal's conjecture, signature (3,3,k): the normalized Eisenstein equation  *)
(* has no solution below the height bound.                                   *)
(*                                                                           *)
(* Statements.                                                               *)
(* - BEAL_TWOCUBES_DOUBLED: the equation in the coordinates A, B             *)
(*   (2 al = A + B rho): rho^e ((A + B rho)^n + (-1)^e (A - B rho)^n) =      *)
(*   -(3^(e (n-1)) (2 s)^n) (from BEAL_TWOCUBES_POLAR and                    *)
(*   BEAL_TWOCUBES_POLAR_STAR).                                              *)
(* - BEAL_TWOCUBES_RESIDUE: its image under the reduction to Z/p that sends  *)
(*   zeta to w, for every p and every w with w^2 + w + 1 = 0 (mod p):        *)
(*   beal_twocubes_local n e A B, with t = 2 s.                              *)
(* - BEAL_TWOCUBES_IMPOSSIBLE: from BEAL_TWOCUBES_RESIDUE,                   *)
(*   BEAL_TWOCUBES_SPARSE, BEAL_TWOCUBES_OFF_DIAG, BEAL_TWOCUBES_CIRCLE and  *)
(*   the computation BEAL_TWOCUBES_VERIFIED (Beal/beal_twocubes_sieve.ml).   *)
(*                                                                           *)
(* For BEAL_TWOCUBES_RESIDUE: the relation beal_twocubes_finite_red p w b c  *)
(* between an Eisenstein integer b and an integer c (b = u + v zeta with     *)
(* integers u, v and c = u + v w modulo p: the graph of the reduction map,   *)
(* as a relation between b and the residue class of c), and the lemmas       *)
(* BEAL_TWOCUBES_FINITE_RED_INT, _NEG1, _RHO, _ADD, _SUB, _MUL, _POW (the    *)
(* relation holds for integers, for rho and 1 + 2 w, and is kept by the      *)
(* ring operations when w^2 + w + 1 = 0 modulo p), _UNIQUE (b determines c   *)
(* modulo p) and _LHS (the two left sides of the statement are related).     *)
(*                                                                           *)
(* The bound of the coordinates is the size condition                        *)
(* (A^2 + 3 B^2)^n <= 4^n 2^177 inside beal_twocubes_check, which follows    *)
(* from BEAL_TWOCUBES_CIRCLE. Proof of BEAL_TWOCUBES_RESIDUE: the reduction  *)
(* map is applied to BEAL_TWOCUBES_DOUBLED through its graph                 *)
(* beal_twocubes_finite_red, which needs no quotient ring and treats every   *)
(* integer p (also 0 and negative p) alike.                                  *)
(*                                                                           *)
(* Used in Beal/beal_twocubes_main.ml (BEAL_TWOCUBES_EXCLUDE).               *)
(* Priority: num (integer and real quantities are annotated or forced).      *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_eisenstein.ml";;
needs "Beal/beal_twocubes_data.ml";;
needs "Beal/beal_twocubes_factor.ml";;
needs "Beal/beal_twocubes_sieve.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The equation in the coordinates A, B.                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_DOUBLED = prove
 (`!n e al s.
        beal_twocubes_solution n e al s
        ==> pbeal_rho pow e *
            ((Cx(real_of_int(beal_twocubes_a al)) +
              Cx(real_of_int(beal_twocubes_b al)) * pbeal_rho) pow n +
             (--Cx(&1)) pow e *
             (Cx(real_of_int(beal_twocubes_a al)) -
              Cx(real_of_int(beal_twocubes_b al)) * pbeal_rho) pow n) =
            --Cx(&1) * Cx(&3) pow (e * (n - 1)) *
            (Cx(&2) * Cx(real_of_int s)) pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_twocubes_solution] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 3 (CONJUNCTS th)) THEN MP_TAC(el 7 (CONJUNCTS th))) THEN
  ASM_SIMP_TAC[BEAL_TWOCUBES_POLAR; BEAL_TWOCUBES_POLAR_STAR; COMPLEX_POW_MUL;
    CNJ_POW] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t)))
   [`(al:complex) pow n`; `cnj al pow n`; `Cx(&2) pow n`; `pbeal_rho pow e`;
    `(--Cx(&1)) pow e`; `Cx(&3) pow (e * (n - 1))`;
    `Cx(real_of_int s) pow n`] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The reduction of the Eisenstein integers modulo p with zeta |-> w, as a   *)
(* relation: b = u + v zeta and c = u + v w (mod p).                         *)
(* ------------------------------------------------------------------------- *)

let beal_twocubes_finite_red = new_definition
 `beal_twocubes_finite_red (p:int) (w:int) (b:complex) (c:int) <=>
        ?(u:int) (v:int).
            b = Cx(real_of_int u) + Cx(real_of_int v) * pbeal_zeta /\
            (c == u + v * w) (mod p)`;;

let BEAL_TWOCUBES_FINITE_RED_INT = prove
 (`!p w (k:int). beal_twocubes_finite_red p w (Cx(real_of_int k)) k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_twocubes_finite_red] THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `&0:int`] THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_TWOCUBES_FINITE_RED_NEG1 = prove
 (`!p w. beal_twocubes_finite_red p w (--Cx(&1)) (-- &1)`,
  ASM_SMT_TAC[BEAL_TWOCUBES_FINITE_RED_INT; CX_NEG]);;

let BEAL_TWOCUBES_FINITE_RED_RHO = prove
 (`!p w. beal_twocubes_finite_red p w pbeal_rho (&1 + &2 * w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_twocubes_finite_red] THEN
  MAP_EVERY EXISTS_TAC [`&1:int`; `&2:int`] THEN
  REWRITE_TAC[int_of_num_th; PBEAL_EIS_RHO_ZETA_ALT] THEN
  CONJ_TAC THENL [CONV_TAC COMPLEX_RING; CONV_TAC INTEGER_RULE]);;

let BEAL_TWOCUBES_FINITE_RED_ADD = prove
 (`!p w b c b' c'.
        beal_twocubes_finite_red p w b c /\
        beal_twocubes_finite_red p w b' c'
        ==> beal_twocubes_finite_red p w (b + b') (c + c')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_twocubes_finite_red] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `u':int` (X_CHOOSE_THEN `v':int` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`u + u':int`; `v + v':int`] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[int_add_th; CX_ADD] THEN CONV_TAC COMPLEX_RING;
    MAP_EVERY UNDISCH_TAC
     [`((c:int) == u + v * w) (mod p)`;
      `((c':int) == u' + v' * w) (mod p)`] THEN
    CONV_TAC INTEGER_RULE]);;

let BEAL_TWOCUBES_FINITE_RED_SUB = prove
 (`!p w b c b' c'.
        beal_twocubes_finite_red p w b c /\
        beal_twocubes_finite_red p w b' c'
        ==> beal_twocubes_finite_red p w (b - b') (c - c')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_twocubes_finite_red] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `u':int` (X_CHOOSE_THEN `v':int` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`u - u':int`; `v - v':int`] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[int_sub_th; CX_SUB] THEN CONV_TAC COMPLEX_RING;
    MAP_EVERY UNDISCH_TAC
     [`((c:int) == u + v * w) (mod p)`;
      `((c':int) == u' + v' * w) (mod p)`] THEN
    CONV_TAC INTEGER_RULE]);;

let BEAL_TWOCUBES_FINITE_RED_MUL = prove
 (`!p w b c b' c'.
        (w pow 2 + w + &1 == &0) (mod p) /\
        beal_twocubes_finite_red p w b c /\
        beal_twocubes_finite_red p w b' c'
        ==> beal_twocubes_finite_red p w (b * b') (c * c')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_twocubes_finite_red] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `u':int` (X_CHOOSE_THEN `v':int` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`u * u' - v * v':int`; `u * v' + v * u' - v * v':int`] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; CX_ADD; CX_SUB;
                    CX_MUL] THEN
    MP_TAC PBEAL_EIS_ZETA_QUADRATIC THEN CONV_TAC COMPLEX_RING;
    MAP_EVERY UNDISCH_TAC
     [`((w:int) pow 2 + w + &1 == &0) (mod p)`;
      `((c:int) == u + v * w) (mod p)`;
      `((c':int) == u' + v' * w) (mod p)`] THEN
    CONV_TAC INTEGER_RULE]);;

let BEAL_TWOCUBES_FINITE_RED_POW = prove
 (`!p w b c n.
        (w pow 2 + w + &1 == &0) (mod p) /\
        beal_twocubes_finite_red p w b c
        ==> beal_twocubes_finite_red p w (b pow n) (c pow n)`,
  REPLICATE_TAC 4 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THEN REWRITE_TAC[complex_pow; INT_POW] THENL
   [ASM_SMT_TAC[BEAL_TWOCUBES_FINITE_RED_INT];
    MATCH_MP_TAC BEAL_TWOCUBES_FINITE_RED_MUL THEN ASM_REWRITE_TAC[]]);;

let BEAL_TWOCUBES_FINITE_RED_UNIQUE = prove
 (`!p w b c c'.
        beal_twocubes_finite_red p w b c /\
        beal_twocubes_finite_red p w b c'
        ==> (c == c') (mod p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_twocubes_finite_red] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `u':int` (X_CHOOSE_THEN `v':int` MP_TAC))) THEN
  ASM_REWRITE_TAC[PBEAL_EIS_ZETA_COORDS; GSYM int_eq] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN SUBST_ALL_TAC) MP_TAC) THEN
  UNDISCH_TAC `((c:int) == u' + v' * w) (mod p)` THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_TWOCUBES_FINITE_RED_LHS = prove
 (`!p w n e (A:int) (B:int).
        (w pow 2 + w + &1 == &0) (mod p)
        ==> beal_twocubes_finite_red p w
              (pbeal_rho pow e *
               ((Cx(real_of_int A) + Cx(real_of_int B) * pbeal_rho) pow n +
                (--Cx(&1)) pow e *
                (Cx(real_of_int A) - Cx(real_of_int B) * pbeal_rho) pow n))
              ((&1 + &2 * w) pow e *
               ((A + B * (&1 + &2 * w)) pow n +
                (-- &1) pow e * (A - B * (&1 + &2 * w)) pow n))`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC BEAL_TWOCUBES_FINITE_RED_INT;
    MATCH_ACCEPT_TAC BEAL_TWOCUBES_FINITE_RED_NEG1;
    MATCH_ACCEPT_TAC BEAL_TWOCUBES_FINITE_RED_RHO;
    FIRST_ASSUM ACCEPT_TAC;
    CONJ_TAC;
    MATCH_MP_TAC BEAL_TWOCUBES_FINITE_RED_ADD;
    MATCH_MP_TAC BEAL_TWOCUBES_FINITE_RED_SUB;
    MATCH_MP_TAC BEAL_TWOCUBES_FINITE_RED_MUL;
    MATCH_MP_TAC BEAL_TWOCUBES_FINITE_RED_POW]));;

(* ------------------------------------------------------------------------- *)
(* The coordinates of a solution satisfy the congruences                     *)
(* beal_twocubes_local.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_RESIDUE = prove
 (`!n e al s.
        beal_twocubes_solution n e al s
        ==> beal_twocubes_local n e (beal_twocubes_a al) (beal_twocubes_b al)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_TWOCUBES_DOUBLED) THEN
  REWRITE_TAC[beal_twocubes_local] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPECL
   [`n:num`; `e:num`; `beal_twocubes_a al`; `beal_twocubes_b al`] o
   MATCH_MP BEAL_TWOCUBES_FINITE_RED_LHS) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `&2 * s:int` THEN
  MATCH_MP_TAC BEAL_TWOCUBES_FINITE_RED_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`w:int`;
    `--Cx(&1) * Cx(&3) pow (e * (n - 1)) *
     (Cx(&2) * Cx(real_of_int s)) pow n`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`p:int`; `w:int`; `--(&3 pow (e * (n - 1)) * (&2 * s) pow n):int`]
   BEAL_TWOCUBES_FINITE_RED_INT) THEN
  REWRITE_TAC[int_neg_th; int_mul_th; int_pow_th; int_of_num_th; CX_NEG;
              CX_MUL; CX_POW; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* No solution with A, B >= 0 below the height bound.                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_TWOCUBES_IMPOSSIBLE = prove
 (`!n e al s.
        beal_twocubes_solution n e al s /\
        &0 <= beal_twocubes_a al /\ &0 <= beal_twocubes_b al /\
        (norm al pow 2) pow n <= &2 pow 177
        ==> F`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o CONJUNCTS o
    GEN_REWRITE_RULE I [beal_twocubes_solution]) THEN
  SUBGOAL_THEN `n < 64` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&7 pow 64 <= &2 pow 177` MP_TAC THENL
     [ALL_TAC; CONV_TAC REAL_RAT_REDUCE_CONV] THEN
    TRANS_TAC REAL_LE_TRANS `&7 pow n` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_POW_MONO];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(norm(al:complex) pow 2) pow n` THEN
    ASM_SMT_TAC[REAL_POW_LE2];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` BEAL_TWOCUBES_VERIFIED) THEN
  ASM_REWRITE_TAC[beal_twocubes_check] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`e:num`; `beal_twocubes_a al`; `beal_twocubes_b al`]) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[BEAL_TWOCUBES_OFF_DIAG];
    ASM_SMT_TAC[BEAL_TWOCUBES_CIRCLE; int_le; int_pow_th; int_mul_th;
      REAL_POW_MUL; REAL_LE_LMUL; REAL_POW_LE];
    ASM_SMT_TAC[BEAL_TWOCUBES_SPARSE];
    ASM_SIMP_TAC[BEAL_TWOCUBES_RESIDUE]]);;
