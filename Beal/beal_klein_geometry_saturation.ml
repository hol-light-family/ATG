(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the saturation test modulo p.       *)
(*                                                                           *)
(* Main results, for a ready lattice L and a triple X of vectors of Gamma L: *)
(*   BEAL_KLEIN_GEO_SATURATE     if X is blocked at p and p x is in the      *)
(*                               lattice of X for x in Gamma L, so is x;     *)
(*   BEAL_KLEIN_GEO_OBSTRUCTION  if X is blocked at the prime p, its volume  *)
(*                               n / d cannot have p dividing n and not d;   *)
(*   BEAL_KLEIN_GEO_COORDS       if X is blocked at 2 and 3 and has volume   *)
(*                               1 / d, its lattice contains Gamma L; in     *)
(*                               particular the first column of L has        *)
(*                               integer coordinates in X, with content      *)
(*                               dividing d.                                 *)
(* BEAL_KLEIN_GEO_OBSTRUCTION and BEAL_KLEIN_GEO_COORDS are two of the five  *)
(* geometry laws (Beal/beal_klein_geometry.ml).                              *)
(*                                                                           *)
(* beal_klein_geo_covers L X m says that the lattice of X contains m times   *)
(* Gamma L. The proof of BEAL_KLEIN_GEO_OBSTRUCTION is an induction on abs m *)
(* (WF_INT_MEASURE) over the nonzero m with beal_klein_geo_covers L X m.     *)
(* Lemmas: BEAL_KLEIN_GEO_GAMMA_NEG, _COVERS_BASIC, _PEEL, _BASIS,           *)
(* _CONTENT_DVD_DET; BEAL_KLEIN_GEOMETRY_SATURATION_RESIDUE_DECOMP (division *)
(* with remainder of an integer by p), _SPLIT, _SPLIT0 (the linear algebra   *)
(* inside BEAL_KLEIN_GEO_SATURATE), _EXISTS_TRIPLE (an integer matrix is a   *)
(* triple of columns).                                                       *)
(* Inputs: Beal/beal_klein_lattice.ml, Beal/beal_klein_geometry_canonical.ml *)
(* (BEAL_KLEIN_GEO_GAMMA_COORD, _GAMMA_ADD, _GAMMA_SCALE, _GAMMA_COMB),      *)
(* Beal/beal_klein_geometry_val_integer.ml (BEAL_KLEIN_GEO_DENOM_STEP).      *)
(* Priority: real (int and num quantities are annotated).                    *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_lattice.ml";;
needs "Beal/beal_klein_geometry_canonical.ml";;

prioritize_num();;
prioritize_real();;

let BEAL_KLEIN_GEO_GAMMA_NEG = prove
 (`!L x. beal_klein_ready L /\ beal_klein_gamma L x ==> beal_klein_gamma L
   (beal_klein_vec_neg x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:beal_klein_mat`; `x:beal_klein_vec`; `-- &1:int`]
    BEAL_KLEIN_GEO_GAMMA_SCALE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  SPEC_TAC(`x:beal_klein_vec`,`x:beal_klein_vec`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_vec_scale; beal_klein_vec_neg;
              int_neg_th; int_of_num_th; PAIR_EQ] THEN REAL_ARITH_TAC);;

(* Division with remainder by p.                                             *)

let BEAL_KLEIN_GEOMETRY_SATURATION_RESIDUE_DECOMP = prove
 (`!(p:num) (v:int).
        0 < p
        ==> ?(r:num) (q:int).
                r < p /\ real_of_int v = &r + &p * real_of_int q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LT_NZ] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`v:int`; `&p:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o AP_TERM `real_of_int`)
    STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`num_of_int(v rem &p)`; `v div &p`] THEN
  ASM_SMT_TAC[]);;

(* The linear algebra inside BEAL_KLEIN_GEO_SATURATE: if X v = p x and       *)
(* v = r + p w, then (X r) / p = x - X w; and X w = x if r = 0.              *)

let BEAL_KLEIN_GEOMETRY_SATURATION_SPLIT = prove
 (`!X x p a b c f g k.
        ~(p = &0) /\
        beal_klein_mat_mulvec X (a + p * f,b + p * g,c + p * k) =
        beal_klein_vec_scale p x
        ==> beal_klein_vec_scale (inv p) (beal_klein_mat_mulvec X (a,b,c)) =
            beal_klein_vec_add x
             (beal_klein_vec_neg (beal_klein_mat_mulvec X (f,g,k)))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(BEAL_KLEIN_MAT_DEFS @ BEAL_KLEIN_VEC_DEFS) THEN
  REWRITE_TAC[PAIR_EQ] THEN CONV_TAC REAL_FIELD);;

let BEAL_KLEIN_GEOMETRY_SATURATION_SPLIT0 = prove
 (`!X x p f g k.
        ~(p = &0) /\
        beal_klein_mat_mulvec X (&0 + p * f,&0 + p * g,&0 + p * k) =
        beal_klein_vec_scale p x
        ==> beal_klein_mat_mulvec X (f,g,k) = x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(BEAL_KLEIN_MAT_DEFS @ BEAL_KLEIN_VEC_DEFS) THEN
  REWRITE_TAC[PAIR_EQ] THEN CONV_TAC REAL_FIELD);;

(* An integer matrix is a triple of columns.                                 *)

let BEAL_KLEIN_GEOMETRY_SATURATION_EXISTS_TRIPLE = prove
 (`!P. (?U:beal_klein_imat. P U) <=> (?a b c. P (a,b,c))`,
  REWRITE_TAC[EXISTS_PAIR_THM]);;

(* If X is blocked and a vector of Gamma is in the lattice after multiplying *)
(* by p, it was already in the lattice (of X).                               *)

let BEAL_KLEIN_GEO_SATURATE = prove
 (`!L X (p:num) x.
        beal_klein_ready L /\ beal_klein_mat_cols X (beal_klein_gamma L) /\ 0
          < p /\ beal_klein_blocked X p /\
        beal_klein_gamma L x /\ beal_klein_in_l X (beal_klein_vec_scale (&p) x)
        ==> beal_klein_in_l X x`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [beal_klein_in_l] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM; beal_klein_ivec_cast] THEN
  MAP_EVERY X_GEN_TAC [`v1:int`; `v2:int`; `v3:int`] THEN
  MP_TAC(SPECL [`p:num`; `v3:int`]
    BEAL_KLEIN_GEOMETRY_SATURATION_RESIDUE_DECOMP) THEN
  MP_TAC(SPECL [`p:num`; `v2:int`]
    BEAL_KLEIN_GEOMETRY_SATURATION_RESIDUE_DECOMP) THEN
  MP_TAC(SPECL [`p:num`; `v1:int`]
    BEAL_KLEIN_GEOMETRY_SATURATION_RESIDUE_DECOMP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `f:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MAP_EVERY X_GEN_TAC [`b:num`; `g:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MAP_EVERY X_GEN_TAC [`c:num`; `k:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(&p = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ; GSYM LT_NZ];
    ALL_TAC] THEN
  UNDISCH_TAC `beal_klein_blocked X p` THEN
  REWRITE_TAC[beal_klein_blocked] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:num`; `b:num`; `c:num`]) THEN
  ASM_SIMP_TAC[BEAL_KLEIN_GEOMETRY_SATURATION_SPLIT] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_KLEIN_GEO_GAMMA_ADD; BEAL_KLEIN_GEO_GAMMA_NEG;
     BEAL_KLEIN_GEO_GAMMA_COMB; beal_klein_ivec_cast; beal_klein_gamma];
    ASM_SMT_TAC[beal_klein_in_l; beal_klein_ivec_cast;
      BEAL_KLEIN_GEOMETRY_SATURATION_SPLIT0]]);;

(* The lattice of X contains m times Gamma.                                  *)

let beal_klein_geo_covers = new_definition
 `beal_klein_geo_covers (L:beal_klein_mat) (X:beal_klein_mat) (m:int) <=>
        !x. beal_klein_gamma L x ==> beal_klein_in_l X (beal_klein_vec_scale
          (real_of_int m) x)`;;

let BEAL_KLEIN_GEO_COVERS_BASIC = prove
 (`!L X (d:int) (n:int).
        beal_klein_ready L /\ beal_klein_mat_cols X (beal_klein_gamma L) /\
        beal_klein_mat_vol X * real_of_int d = real_of_int n
        ==> beal_klein_geo_covers L X (&108 * n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_klein_geo_covers] THEN
  ASM_SMT_TAC[BEAL_KLEIN_GEO_GAMMA_COORD; BEAL_KLEIN_GEO_GAMMA_SCALE;
    BEAL_KLEIN_VEC_SCALE_SCALE]);;

let BEAL_KLEIN_GEO_PEEL = prove
 (`!L X (p:num) (m:int).
        beal_klein_ready L /\ beal_klein_mat_cols X (beal_klein_gamma L) /\ 0
          < p /\ beal_klein_blocked X p /\
        beal_klein_geo_covers L X (&p * m)
        ==> beal_klein_geo_covers L X m`,
  REWRITE_TAC[beal_klein_geo_covers] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_KLEIN_GEO_SATURATE THEN
  MAP_EVERY EXISTS_TAC [`L:beal_klein_mat`; `p:num`] THEN
  ASM_SMT_TAC[BEAL_KLEIN_GEO_GAMMA_SCALE; BEAL_KLEIN_VEC_SCALE_SCALE]);;

let BEAL_KLEIN_GEO_BASIS = prove
 (`!L X (m:int) (d:int) (n:int).
        beal_klein_ready L /\ beal_klein_geo_covers L X m /\
        beal_klein_mat_vol X * real_of_int d = real_of_int n
        ==> ?U:beal_klein_imat.
                beal_klein_mat_mul X (beal_klein_imat_cast U) =
                  beal_klein_mat_scale (real_of_int m) L /\
                n * beal_klein_imat_det U = m pow 3 * d`,
  GEN_REWRITE_TAC I [BEAL_KLEIN_GEOMETRY_CANONICAL_FORALL_TRIPLE] THEN
  MAP_EVERY X_GEN_TAC
   [`la:beal_klein_vec`; `lb:beal_klein_vec`; `lc:beal_klein_vec`;
    `X:beal_klein_mat`; `m:int`; `d:int`; `n:int`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `(la,lb,lc):beal_klein_mat` BEAL_KLEIN_GEO_GAMMA_COLS) THEN
  ASM_REWRITE_TAC[beal_klein_mat_cols] THEN STRIP_TAC THEN
  UNDISCH_TAC `beal_klein_geo_covers (la,lb,lc) X m` THEN
  REWRITE_TAC[beal_klein_geo_covers] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `la:beal_klein_vec` th) THEN
    MP_TAC(SPEC `lb:beal_klein_vec` th) THEN
    MP_TAC(SPEC `lc:beal_klein_vec` th)) THEN
  ASM_REWRITE_TAC[beal_klein_in_l; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `c:beal_klein_ivec` THEN DISCH_TAC THEN
  X_GEN_TAC `b:beal_klein_ivec` THEN DISCH_TAC THEN
  X_GEN_TAC `a:beal_klein_ivec` THEN DISCH_TAC THEN
  EXISTS_TAC `(a,b,c):beal_klein_imat` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[beal_klein_imat_cast; beal_klein_mat_mul;
                    beal_klein_mat_scale];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `beal_klein_mat_vol`) THEN
  REWRITE_TAC[BEAL_KLEIN_MAT_VOL_MUL_INT; BEAL_KLEIN_MAT_VOL_SCALE] THEN
  UNDISCH_TAC `beal_klein_ready (la,lb,lc)` THEN
  REWRITE_TAC[beal_klein_ready] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[int_eq; int_mul_th; int_pow_th] THEN
  UNDISCH_TAC `beal_klein_mat_vol X * real_of_int d = real_of_int n` THEN
  CONV_TAC REAL_RING);;

(* If X is blocked at p, its volume cannot have positive p-order.            *)

let BEAL_KLEIN_GEO_OBSTRUCTION = prove
 (`!L X (p:num) (n:int) (d:int).
        beal_klein_ready L /\ beal_klein_mat_cols X (beal_klein_gamma L) /\
        prime p /\ beal_klein_blocked X p /\
        beal_klein_mat_vol X * real_of_int d = real_of_int n /\
        ~(n = &0) /\ &p divides n /\ ~(&p divides d)
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m:int. ~(~(m = &0) /\ beal_klein_geo_covers L X m)`
  MP_TAC THENL
   [MATCH_MP_TAC WF_INT_MEASURE THEN EXISTS_TAC `abs:int->int` THEN
    REWRITE_TAC[INT_ABS_POS] THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL BEAL_KLEIN_GEO_BASIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `U:beal_klein_imat`
     (ASSUME_TAC o CONJUNCT2)) THEN
    SUBGOAL_THEN `(&p:int) divides m` MP_TAC THENL
     [MP_TAC(SPECL [`p:num`; `(m:int) pow 3`; `d:int`]
        PRIME_INT_DIVPROD_EQ) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[INT_ARITH `(m:int) pow 3 = m * m * m`;
        PRIME_INT_DIVPROD_EQ];
      ALL_TAC] THEN
    ASM_SMT_TAC[int_divides; BEAL_KLEIN_GEO_DENOM_STEP; BEAL_KLEIN_GEO_PEEL;
      LT_NZ];
    ASM_SMT_TAC[BEAL_KLEIN_GEO_COVERS_BASIC]]);;

let BEAL_KLEIN_GEO_CONTENT_DVD_DET = prove
 (`!a b c:beal_klein_ivec. beal_klein_ivec_content a divides
   beal_klein_imat_det (a,b,c)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_ivec_content; beal_klein_imat_det;
              beal_klein_ivec_dot; beal_klein_ivec_cross] THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;

(* If X is blocked at 2 and 3 with volume 1/d, its lattice contains Gamma.   *)
(* In particular this gives coordinates of the first basis vector of L.      *)

let BEAL_KLEIN_GEO_COORDS = prove
 (`!L X (d:int).
        beal_klein_ready L /\ beal_klein_mat_cols X (beal_klein_gamma L) /\
        beal_klein_mat_vol X * real_of_int d = &1 /\
        beal_klein_blocked X 2 /\ beal_klein_blocked X 3
        ==> ?u:beal_klein_ivec.
                beal_klein_mat_mulvec X (beal_klein_ivec_cast u) = FST L /\
                beal_klein_ivec_content u divides d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_klein_geo_covers L X (&1)` ASSUME_TAC THENL
   [REPLICATE_TAC 2
     (MATCH_MP_TAC BEAL_KLEIN_GEO_PEEL THEN EXISTS_TAC `2` THEN
      ASM_REWRITE_TAC[ARITH]) THEN
    REPLICATE_TAC 3
     (MATCH_MP_TAC BEAL_KLEIN_GEO_PEEL THEN EXISTS_TAC `3` THEN
      ASM_REWRITE_TAC[ARITH]) THEN
    ASM_SMT_TAC[BEAL_KLEIN_GEO_COVERS_BASIC; int_of_num_th];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`L:beal_klein_mat`; `X:beal_klein_mat`; `&1:int`; `d:int`; `&1:int`]
   BEAL_KLEIN_GEO_BASIS) THEN
  ASM_SMT_TAC[BEAL_KLEIN_MAT_ONE_SCALE;
    BEAL_KLEIN_GEOMETRY_SATURATION_EXISTS_TRIPLE; beal_klein_imat_cast;
    beal_klein_mat_mul; BEAL_KLEIN_GEO_CONTENT_DVD_DET]);;
