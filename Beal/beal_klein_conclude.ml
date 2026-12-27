(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): soundness of the elimination        *)
(* certificates.                                                             *)
(*                                                                           *)
(* Main result: BEAL_KLEIN_ELIMINATION_CONCLUDE (proved here from the other  *)
(* statements, as is BEAL_KLEIN_ELIMINATION_ELIMINATE): there is no          *)
(* solution. The theorem has no hypothesis: the candidate goal and the laws  *)
(* of the two theories are cited as theorems (see the inputs); the box goal  *)
(* is cited inside BEAL_KLEIN_BOX_EXCLUDE (BEAL_KLEIN_SIEVE_BOXGOAL); for    *)
(* the verification of the certificates the proof cites the theorem          *)
(* BEAL_KLEIN_VERIFY_CERTIFIED of Beal/beal_klein_verify.ml.                 *)
(*                                                                           *)
(* The statements of the soundness argument (prefix                          *)
(* BEAL_KLEIN_ELIMINATION): _DIVIDES_IFF; the predicate                      *)
(* beal_klein_elimination_realizes and _REALIZES_SELECT;                     *)
(* beal_klein_elimination_point, _POINT_RAT, _TEST_IFF, _TEST_ONE;           *)
(* _NO_GOOD; beal_klein_elimination_matrix, _RELATION, _OF_BASIS,            *)
(* _OF_BLOCKED, _NO_OBSTRUCTION, _NO_BOX; _ELIMINATE.                        *)
(*                                                                           *)
(* The argument. Given a solution that realizes a candidate, we get a        *)
(* realization of the chart by a matrix X (volume d, integral model A,       *)
(* columns in the rational span of the lattice). Thus the meaning of all     *)
(* test calls is identified (BEAL_KLEIN_ELIMINATION_TEST_IFF). After that:   *)
(* - good prime certificates: apply the good prime criterion at X z;         *)
(* - triple certificates: the columns specified by the certificate, namely   *)
(*   X P / r, are in Gamma; their volume is known and blocking at p can be   *)
(*   verified. Thus: obstruction contradicts the divisibility of the volume  *)
(*   by p; box reduces to the box search by BEAL_KLEIN_BOX_EXCLUDE, the      *)
(*   quartic tensor having been checked too.                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - BEAL_KLEIN_ELIMINATION_DIVIDES_IFF: divisibility of integers against    *)
(*   integrality of a real quotient.                                         *)
(* - The realization of the chart (A,d) by X is                              *)
(*   beal_klein_elimination_realizes L X (A,d); a solution is u v z.         *)
(* - BEAL_KLEIN_ELIMINATION_ELIMINATE takes the disjunction of the three     *)
(*   kinds of certificate.                                                   *)
(* - The definitions are by tuple patterns, and the lemmas                   *)
(*   BEAL_KLEIN_CONCLUDE_REALIZES, _TEST, _BASIS, _BOX restate them for a    *)
(*   chart c with FST c and SND c; BEAL_KLEIN_CONCLUDE_MATRIX gives the      *)
(*   columns of the matrix of a triple and BEAL_KLEIN_CONCLUDE_POINT_SCALE   *)
(*   is an equation for the proof of BEAL_KLEIN_ELIMINATION_TEST_IFF.        *)
(*                                                                           *)
(* Inputs: Beal/beal_klein_certificate.ml, Beal/beal_klein_box.ml            *)
(* (BEAL_KLEIN_BOX_EXCLUDE), Beal/beal_klein_initial_global.ml               *)
(* (BEAL_KLEIN_INITIAL_CANDIDATEGOAL), Beal/beal_klein_lattice.ml,           *)
(* Beal/beal_klein_map.ml; Beal/beal_klein_physical.ml (the laws of the      *)
(* physical theory: BEAL_KLEIN_PHYS_FRAMEQ, _MAINVOL, _SIDEVOL, _MAINMODEL,  *)
(* _SIDEMODEL, _EVAL, _HOM, _CHANGEMODEL); Beal/beal_klein_geometry.ml (the  *)
(* laws of the geometry theory: BEAL_KLEIN_GEO_GOOD,                         *)
(* BEAL_KLEIN_GEO_OBSTRUCTION); BEAL_KLEIN_VERIFY_CERTIFIED of               *)
(* Beal/beal_klein_verify.ml.                                                *)
(* Used in Beal/beal_klein_signature347.ml.                                  *)
(* Priority: real (int and num quantities are annotated).                    *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_map.ml";;
needs "Beal/beal_klein_lattice.ml";;
needs "Beal/beal_klein_box.ml";;
needs "Beal/beal_klein_certificate.ml";;
needs "Beal/beal_klein_verify.ml";;
needs "Beal/beal_klein_physical.ml";;
needs "Beal/beal_klein_geometry.ml";;
needs "Beal/beal_klein_initial_global.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Number checks.                                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_ELIMINATION_DIVIDES_IFF = prove
 (`!(a:int) (b:int) (x:real).
        ~(a = &0) /\ real_of_int b = real_of_int a * x
        ==> (a divides b <=> integer x)`,
  ASM_SMT_TAC[int_divides; INTEGER_REAL_OF_INT; int_mul_th;
    REAL_EQ_MUL_LCANCEL; REAL_OF_INT_OF_REAL]);;

(* ------------------------------------------------------------------------- *)
(* Realization of the selected chart.                                        *)
(* ------------------------------------------------------------------------- *)

let beal_klein_elimination_realizes = new_definition
 `beal_klein_elimination_realizes (L:beal_klein_mat) (X:beal_klein_mat)
   ((A,d):beal_klein_iform#int) <=>
        ~(d = &0) /\
        beal_klein_mat_vol X = real_of_int d /\
        beal_klein_model X (&1) (beal_klein_iform_cast A) /\
        beal_klein_mat_cols X (beal_klein_in_q L)`;;

(* The same for a chart that is not written as a pair, and the test.         *)

let BEAL_KLEIN_CONCLUDE_REALIZES = prove
 (`!L X c. beal_klein_elimination_realizes L X c <=>
           ~(SND c = &0) /\
           beal_klein_mat_vol X = real_of_int(SND c) /\
           beal_klein_model X (&1) (beal_klein_iform_cast (FST c)) /\
           beal_klein_mat_cols X (beal_klein_in_q L)`,
  ASM_SMT_TAC[beal_klein_elimination_realizes]);;

let BEAL_KLEIN_CONCLUDE_TEST = prove
 (`!c z (r:int) (s:int).
        beal_klein_elimination_test c z r s <=>
        (r pow 4 * s) divides (-- &3 * beal_klein_iform_q (FST c) z) /\
        (SND c pow 2 * r pow 6 * s) divides (beal_klein_iform_h (FST c) z) /\
        (&9 * SND c pow 6 * r pow 14 * s) divides
        (&12 * beal_klein_iform_t9 (FST c) z)`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; beal_klein_elimination_test]);;

let BEAL_KLEIN_ELIMINATION_REALIZES_SELECT = prove
 (`!L (A:beal_klein_iform) v (a:beal_klein_iinvdata).
          beal_klein_mat_vol L = &1 /\ beal_klein_model L (&1)
            (beal_klein_iform_cast A) /\ beal_klein_in_l L v /\
          beal_klein_iinvdata_cast a = beal_klein_phys_invs v /\
            ~(SND(beal_klein_elimination_select a) = &0)
          ==> ?X. beal_klein_elimination_realizes L X
            (beal_klein_elimination_select a)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int`; `h:int`; `t:int`; `j:int`] THEN
  STRIP_TAC THEN
  (* The frame vectors are in the rational span.                            *)
  MP_TAC(SPEC_ALL BEAL_KLEIN_PHYS_FRAMEQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_klein_in_q L v` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_KLEIN_IN_L_IN_Q THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `real_of_int j = beal_klein_phys_j v` ASSUME_TAC THENL
   [UNDISCH_TAC
     `beal_klein_iinvdata_cast (q,h,t,j) = beal_klein_phys_invs v` THEN
    SIMP_TAC[beal_klein_iinvdata_cast; beal_klein_phys_invs; PAIR_EQ];
    ALL_TAC] THEN
  UNDISCH_TAC `~(SND(beal_klein_elimination_select (q,h,t,j)) = &0)` THEN
  ASM_CASES_TAC `~(beal_klein_iinvdata_m (q,h,t,j) = &0)` THENL
   [(* The main frame (v, k, w).                                            *)
    ASM_REWRITE_TAC[beal_klein_elimination_select] THEN
    EXISTS_TAC `beal_klein_phys_mainbasis v (&1) (&0)` THEN
    ASM_SMT_TAC[beal_klein_elimination_realizes; BEAL_KLEIN_PHYS_MAINVOL;
      BEAL_KLEIN_ISMAP_CAST_M; BEAL_KLEIN_ISMAP_CAST_MAINFORM;
        BEAL_KLEIN_PHYS_MAINMODEL; beal_klein_phys_mainbasis;
      beal_klein_mat_cols; BEAL_KLEIN_VEC_ZERO_SCALE; BEAL_KLEIN_VEC_ONE_SCALE;
      BEAL_KLEIN_VEC_ADD_ZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `~(j:int = &0)` THENL
   [(* The main frame (v, k, l).                                            *)
    ASM_REWRITE_TAC[beal_klein_elimination_select] THEN
    EXISTS_TAC `beal_klein_phys_mainbasis v (&0) (&1)` THEN
    ASM_REWRITE_TAC[beal_klein_elimination_realizes;
      BEAL_KLEIN_PHYS_MAINVOL;
      BEAL_KLEIN_ISMAP_CAST_MAINFORM; int_of_num_th;
      BEAL_KLEIN_PHYS_MAINMODEL] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[beal_klein_phys_mainbasis; beal_klein_mat_cols;
      BEAL_KLEIN_VEC_ZERO_SCALE; BEAL_KLEIN_VEC_ONE_SCALE;
      BEAL_KLEIN_VEC_ZERO_ADD];
    ALL_TAC] THEN
  (* The side frame (v, w, l).                                              *)
  ASM_REWRITE_TAC[beal_klein_elimination_select] THEN DISCH_TAC THEN
  EXISTS_TAC `beal_klein_phys_sidebasis v` THEN
  ASM_SMT_TAC[beal_klein_elimination_realizes; BEAL_KLEIN_PHYS_SIDEVOL;
    BEAL_KLEIN_ISMAP_CAST_N; BEAL_KLEIN_ISMAP_CAST_SIDEFORM;
    BEAL_KLEIN_PHYS_SIDEMODEL; beal_klein_phys_sidebasis;
      beal_klein_mat_cols]);;

(* ------------------------------------------------------------------------- *)
(* The test on vectors.                                                      *)
(* ------------------------------------------------------------------------- *)

let beal_klein_elimination_point = new_definition
 `beal_klein_elimination_point (X:beal_klein_mat) (z:beal_klein_ivec) (r:int) =
        beal_klein_vec_scale (inv(real_of_int r)) (beal_klein_mat_mulvec X
          (beal_klein_ivec_cast z))`;;

let BEAL_KLEIN_ELIMINATION_POINT_RAT = prove
 (`!L X c z (r:int).
        beal_klein_elimination_realizes L X c /\ ~(r = &0) ==> beal_klein_in_q
          L (beal_klein_elimination_point X z r)`,
  ASM_SMT_TAC[BEAL_KLEIN_CONCLUDE_REALIZES; beal_klein_elimination_point;
    BEAL_KLEIN_IN_Q_SCALE_INV; BEAL_KLEIN_IN_Q_MULVEC]);;

(* The vector X z is r times the point (for the proof of                     *)
(* BEAL_KLEIN_ELIMINATION_TEST_IFF).                                         *)

let BEAL_KLEIN_CONCLUDE_POINT_SCALE = prove
 (`!X z (r:int).
        ~(r = &0)
        ==> beal_klein_mat_mulvec X (beal_klein_ivec_cast z) =
            beal_klein_vec_scale (real_of_int r)
              (beal_klein_elimination_point X z r)`,
  ASM_SMT_TAC[beal_klein_elimination_point; BEAL_KLEIN_VEC_SCALE_SCALE;
    REAL_MUL_RINV; BEAL_KLEIN_VEC_ONE_SCALE]);;

let BEAL_KLEIN_ELIMINATION_TEST_IFF = prove
 (`!L X c z (r:int) (s:int).
          beal_klein_elimination_realizes L X c /\ ~(r = &0) /\ ~(s = &0)
          ==> (beal_klein_elimination_test c z r s <=>
               integer(beal_klein_phys_bigk (beal_klein_elimination_point X z
                 r) / real_of_int s) /\
               integer(beal_klein_phys_h (beal_klein_elimination_point X z r)
                 / real_of_int s) /\
               integer(beal_klein_phys_bigt (beal_klein_elimination_point X z
                 r) / real_of_int s))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_KLEIN_CONCLUDE_REALIZES] THEN STRIP_TAC THEN
  (* The values of the forms of the chart at z, by BEAL_KLEIN_PHYS_EVAL and *)
  (* BEAL_KLEIN_PHYS_HOM.                                                   *)
  MP_TAC(SPECL
   [`X:beal_klein_mat`; `&1`;
    `beal_klein_iform_cast (FST(c:beal_klein_iform#int))`;
    `beal_klein_ivec_cast z`]
   BEAL_KLEIN_PHYS_EVAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_KLEIN_CONCLUDE_POINT_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL
   [`real_of_int r`; `beal_klein_elimination_point X z r`]
   BEAL_KLEIN_PHYS_HOM) THEN
  REWRITE_TAC[beal_klein_phys_invs; PAIR_EQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM BEAL_KLEIN_ISMAP_CAST_Q; GSYM BEAL_KLEIN_ISMAP_CAST_H;
    GSYM BEAL_KLEIN_ISMAP_CAST_T9; beal_klein_phys_q; beal_klein_phys_t] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(real_of_int s = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  REWRITE_TAC[BEAL_KLEIN_CONCLUDE_TEST] THEN
  BINOP_TAC THENL [ALL_TAC; BINOP_TAC] THEN
  MATCH_MP_TAC BEAL_KLEIN_ELIMINATION_DIVIDES_IFF THEN
  ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ;
    int_mul_th; int_neg_th; int_pow_th; int_of_num_th] THEN
  UNDISCH_TAC `~(real_of_int s = &0)` THEN CONV_TAC REAL_FIELD);;

let BEAL_KLEIN_ELIMINATION_TEST_ONE = prove
 (`!L X c z (r:int).
          beal_klein_elimination_realizes L X c /\ ~(r = &0)
          ==> (beal_klein_elimination_test c z r (&1) <=> beal_klein_test
            (beal_klein_elimination_point X z r))`,
  ASM_SMT_TAC[BEAL_KLEIN_ELIMINATION_TEST_IFF; beal_klein_test]);;

(* ------------------------------------------------------------------------- *)
(* The good prime step.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_ELIMINATION_NO_GOOD = prove
 (`!L X c (p:num) z.
          beal_klein_elimination_realizes L X c /\ beal_klein_ready L /\
            beal_klein_elimination_good c p z ==> F`,
  REPEAT GEN_TAC THEN
  PURE_REWRITE_TAC[beal_klein_elimination_good] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&p:int = &0) /\ ~(&1:int = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN UNDISCH_TAC `5 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  (* The good prime criterion at the point X z.                             *)
  SUBGOAL_THEN
   `beal_klein_test (beal_klein_vec_scale (inv(&p))
      (beal_klein_elimination_point X z (&1)))`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_KLEIN_GEO_GOOD; BEAL_KLEIN_ELIMINATION_POINT_RAT;
      BEAL_KLEIN_ELIMINATION_TEST_IFF];
    ALL_TAC] THEN
  (* But the certificate says that the test fails at X z / p.               *)
  ASM_SMT_TAC[BEAL_KLEIN_ELIMINATION_TEST_ONE; beal_klein_elimination_point;
    BEAL_KLEIN_VEC_ONE_SCALE]);;

(* ------------------------------------------------------------------------- *)
(* The triple steps.                                                         *)
(* ------------------------------------------------------------------------- *)

let beal_klein_elimination_matrix = new_definition
 `beal_klein_elimination_matrix (X:beal_klein_mat) ((P,r):beal_klein_imat#int)
   =
        beal_klein_mat_scale (inv(real_of_int r)) (beal_klein_mat_mul X
          (beal_klein_imat_cast P))`;;

let BEAL_KLEIN_ELIMINATION_RELATION = prove
 (`!X P (r:int).
        ~(r = &0)
        ==> beal_klein_mat_mul X (beal_klein_imat_cast P) =
            beal_klein_mat_scale (real_of_int r)
              (beal_klein_elimination_matrix X (P,r))`,
  ASM_SMT_TAC[beal_klein_elimination_matrix; BEAL_KLEIN_MAT_SCALE_SCALE;
    REAL_MUL_RINV; BEAL_KLEIN_MAT_ONE_SCALE]);;

(* The basis test for a chart and a matrix that are not written as tuples,   *)
(* and the columns of the matrix of a triple: the points of its vectors.     *)

let BEAL_KLEIN_CONCLUDE_BASIS = prove
 (`!c P (r:int) (n:int) (d:int).
        beal_klein_elimination_basis c (P,r) n d <=>
        ~(r = &0) /\
        SND c * beal_klein_imat_det P * d = r pow 3 * n /\
        beal_klein_elimination_test c (FST P) r (&1) /\
        beal_klein_elimination_test c (FST(SND P)) r (&1) /\
        beal_klein_elimination_test c (SND(SND P)) r (&1)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_elimination_basis]);;

let BEAL_KLEIN_CONCLUDE_MATRIX = prove
 (`!X P (r:int).
        beal_klein_elimination_matrix X (P,r) =
        (beal_klein_elimination_point X (FST P) r,
         beal_klein_elimination_point X (FST(SND P)) r,
         beal_klein_elimination_point X (SND(SND P)) r)`,
  ASM_SMT_TAC[beal_klein_elimination_matrix;
    beal_klein_elimination_point; beal_klein_imat_cast; beal_klein_mat_mul;
    beal_klein_mat_scale]);;

let BEAL_KLEIN_ELIMINATION_OF_BASIS = prove
 (`!L X c P (r:int) (n:int) (d:int).
          beal_klein_elimination_realizes L X c /\
            beal_klein_elimination_basis c (P,r) n d
          ==> ~(r = &0) /\
              beal_klein_mat_cols (beal_klein_elimination_matrix X (P,r))
                (beal_klein_gamma L) /\
              beal_klein_mat_vol (beal_klein_elimination_matrix X (P,r)) *
                real_of_int d = real_of_int n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BEAL_KLEIN_CONCLUDE_BASIS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* The columns are the points of the three vectors of the triple.       *)
    ASM_SMT_TAC[BEAL_KLEIN_CONCLUDE_MATRIX; beal_klein_mat_cols;
      beal_klein_gamma; BEAL_KLEIN_ELIMINATION_TEST_ONE;
      BEAL_KLEIN_ELIMINATION_POINT_RAT];
    (* The volume.                                                          *)
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [BEAL_KLEIN_CONCLUDE_REALIZES]) THEN
    SUBGOAL_THEN `~(real_of_int r = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
    UNDISCH_TAC
     `SND(c:beal_klein_iform#int) * beal_klein_imat_det P * d =
      r pow 3 * n` THEN
    ASM_REWRITE_TAC[int_eq; int_mul_th; int_pow_th;
                    beal_klein_elimination_matrix; BEAL_KLEIN_MAT_VOL_SCALE;
                    BEAL_KLEIN_MAT_VOL_MUL_INT] THEN
    CONV_TAC REAL_FIELD]);;

let BEAL_KLEIN_ELIMINATION_OF_BLOCKED = prove
 (`!L X c P (r:int) (p:num).
          beal_klein_elimination_realizes L X c /\ ~(r = &0) /\ ~(p = 0) /\
          beal_klein_elimination_blocked c (P,r) p
          ==> beal_klein_blocked (beal_klein_elimination_matrix X (P,r)) p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_elimination_blocked; beal_klein_blocked] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `w:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:num`; `y:num`; `w:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `q ==> (~p ==> ~q) ==> p`) THEN
  (* The test of the certificate is the test of the combination over p.     *)
  ASM_SIMP_TAC[BEAL_KLEIN_ELIMINATION_TEST_ONE; INT_ENTIRE; INT_OF_NUM_EQ] THEN
  SUBGOAL_THEN
   `beal_klein_elimination_point X (beal_klein_imat_mulvec P (&x,&y,&w))
      (r * &p) =
    beal_klein_vec_scale (inv(&p))
      (beal_klein_mat_mulvec (beal_klein_elimination_matrix X (P,r))
        (&x,&y,&w))`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[beal_klein_elimination_point; beal_klein_elimination_matrix;
              BEAL_KLEIN_ISMAP_CAST_MULVEC; beal_klein_ivec_cast;
              int_of_num_th; int_mul_th; BEAL_KLEIN_MAT_MULVEC_MULVEC;
              BEAL_KLEIN_MAT_SCALE_MULVEC; BEAL_KLEIN_VEC_SCALE_SCALE;
              REAL_INV_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let BEAL_KLEIN_ELIMINATION_NO_OBSTRUCTION = prove
 (`!L X c tr (p:num) (n:int) (d:int).
          beal_klein_elimination_realizes L X c /\ beal_klein_ready L /\
            beal_klein_elimination_obstruction c tr p n d
          ==> F`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[beal_klein_elimination_obstruction;
    BEAL_KLEIN_ELIMINATION_OF_BASIS; BEAL_KLEIN_ELIMINATION_OF_BLOCKED;
    PRIME_0; BEAL_KLEIN_GEO_OBSTRUCTION]);;

(* The box test for a chart that is not written as a pair.                   *)

let BEAL_KLEIN_CONCLUDE_BOX = prove
 (`!c P (r:int) Ab (g:int) (d:int).
        beal_klein_elimination_box c (P,r) (Ab,g,d) <=>
        beal_klein_elimination_basis c (P,r) (&1) d /\
        beal_klein_elimination_blocked c (P,r) 2 /\
        beal_klein_elimination_blocked c (P,r) 3 /\
        beal_klein_iform_scale g (beal_klein_iform_pull (FST c) P) =
        beal_klein_iform_scale (r pow 4) Ab`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; beal_klein_elimination_box]);;

let BEAL_KLEIN_ELIMINATION_NO_BOX = prove
 (`!L X c tr b u v z.
          beal_klein_elimination_realizes L X c /\ beal_klein_ready L /\
          beal_klein_solution u v z /\ beal_klein_lifted u v z (FST L) /\
          MEM b beal_klein_boxes /\ beal_klein_elimination_box c tr b
          ==> F`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`P:beal_klein_imat`; `r:int`] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  X_GEN_TAC `Ab:beal_klein_iform` THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:int`; `d:int`; `u:int`; `v:int`; `z:int`] THEN
  PURE_REWRITE_TAC[BEAL_KLEIN_CONCLUDE_BOX] THEN STRIP_TAC THEN
  (* The triple is a basis in Gamma of volume 1 / d, blocked at 2 and 3.    *)
  MP_TAC(SPECL
   [`L:beal_klein_mat`; `X:beal_klein_mat`; `c:beal_klein_iform#int`;
    `P:beal_klein_imat`; `r:int`; `&1:int`; `d:int`]
   BEAL_KLEIN_ELIMINATION_OF_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[int_of_num_th] THEN STRIP_TAC THEN
  MP_TAC BEAL_KLEIN_ELIMINATION_OF_BLOCKED THEN
  DISCH_THEN(MP_TAC o SPECL
   [`L:beal_klein_mat`; `X:beal_klein_mat`; `c:beal_klein_iform#int`;
    `P:beal_klein_imat`; `r:int`]) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN REPEAT DISCH_TAC THEN
  (* Its tensor is the model of the box.                                    *)
  SUBGOAL_THEN
   `beal_klein_model (beal_klein_elimination_matrix X (P,r)) (real_of_int g)
      (beal_klein_iform_cast Ab)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_KLEIN_PHYS_CHANGEMODEL THEN
    MAP_EVERY EXISTS_TAC
     [`X:beal_klein_mat`; `beal_klein_imat_cast P`; `real_of_int r`;
      `beal_klein_iform_cast (FST(c:beal_klein_iform#int))`] THEN
    ASM_SMT_TAC[BEAL_KLEIN_ELIMINATION_RELATION;
      BEAL_KLEIN_CONCLUDE_REALIZES; BEAL_KLEIN_ISMAP_CAST_FORM_SCALE;
      BEAL_KLEIN_ISMAP_CAST_PULL];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_KLEIN_BOX_EXCLUDE]);;

let BEAL_KLEIN_ELIMINATION_ELIMINATE = prove
 (`!L X c u v z.
          beal_klein_elimination_realizes L X c /\ beal_klein_ready L /\
          beal_klein_solution u v z /\ beal_klein_lifted u v z (FST L) /\
          ((?p w. beal_klein_elimination_good c p w) \/
           (?tr p n d. beal_klein_elimination_obstruction c tr p n d) \/
           (?tr b. MEM b beal_klein_boxes /\ beal_klein_elimination_box c tr
             b))
          ==> F`,
  ASM_SMT_TAC[BEAL_KLEIN_ELIMINATION_NO_GOOD;
    BEAL_KLEIN_ELIMINATION_NO_OBSTRUCTION; BEAL_KLEIN_ELIMINATION_NO_BOX]);;

(* Close the argument. The candidate goal, the laws of the two theories,     *)
(* the box goal and the verification are theorems cited in the proofs        *)
(* (BEAL_KLEIN_INITIAL_CANDIDATEGOAL, BEAL_KLEIN_SIEVE_BOXGOAL,              *)
(* BEAL_KLEIN_VERIFY_CERTIFIED).                                             *)

let BEAL_KLEIN_ELIMINATION_CONCLUDE = prove
 (`!u v z. ~(beal_klein_solution u v z)`,
  ASM_SMT_TAC[BEAL_KLEIN_INITIAL_CANDIDATEGOAL; BEAL_KLEIN_VERIFY_CERTIFIED;
    beal_klein_elimination_certified;
    BEAL_KLEIN_ELIMINATION_REALIZES_SELECT; beal_klein_ready;
    BEAL_KLEIN_ELIMINATION_ELIMINATE]);;
