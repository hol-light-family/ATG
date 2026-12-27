(* ========================================================================= *)
(* Adelic GL_N and GL_2.                                                     *)
(*                                                                           *)
(* Contents:                                                                 *)
(* - finite_adele_splice, local_gl_embedding, finite_gl_embedding: the       *)
(* splice of a finite adele at P, the group homomorphism GL_N(K_P) ->        *)
(* GL_N(A_f) and the group monomorphism GL_N(A_f) -> GL_N(A_k), K_P the      *)
(* fraction field of the P-adic completion; the image of the second is       *)
(* finite_adelic_gl_subgroup;                                                *)
(* - finite_adele_ideal_ball: the finite adeles x with x_P in N O_P at every *)
(* nonzero prime P;                                                          *)
(* - hecke_generator: diag(w, 1) at P, in GL_2(A_k).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 85 theorems of this file are kept.  *)

needs "Algebra/linear_groups.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "FLT/adeles.ml";;
needs "FLT/adele_ring.ml";;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The finite adele a with P-component t.                                   *)

let finite_adele_splice = new_definition
 `finite_adele_splice (r:A ring) (P:A->bool)
     (a:finite_adele)
     (t:adic_number) =
        RESTRICTION {q | prime_ideal r q /\ ~(q = {ring_0 r})}
                    (\q. if q = P then t else a q)`;;

(* Any size N: g at P, the identity matrix at the other primes. A group     *)
(* homomorphism on GL_N(K_P) (theorem, P a nonzero prime).                  *)

let local_gl_embedding = new_definition
 `local_gl_embedding (r:A ring) (P:A->bool)
     (g:adic_number^N^N) =
        (lambda i j. finite_adele_splice r P
                      (if i = j then ring_1 (finite_adele_ring r)
                       else ring_0 (finite_adele_ring r))
                      (g$i$j))
        :finite_adele^N^N`;;

(* GL_N(A_f) -> GL_N(A_k), the identity matrix at the infinite places.      *)

let finite_gl_embedding = new_definition
 `finite_gl_embedding (k:A ring)
     (g:finite_adele^N^N) =
        (lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                      else ring_0 (infinite_adele_ring k)),
                     g$i$j)
        :adele^N^N`;;

(* The x with x_P in N O_P at every nonzero prime P (= {0} for N = {0}).    *)

let finite_adele_ideal_ball = new_definition
 `finite_adele_ideal_ball (r:A ring) (n:A->bool) =
        {x | x IN ring_carrier(finite_adele_ring r) /\
             !q. prime_ideal r q /\ ~(q = {ring_0 r})
                 ==> x q IN
                     IMAGE (ring_fractionate (adic_completion_ring r q)
                             {a | ring_regular (adic_completion_ring r q) a})
                           (ideal_generated (adic_completion_ring r q)
                             (IMAGE (adic_completion_ring_map r q) n))}`;;

(* diag(w, 1) at P, through the two embeddings, with w a uniformizer (an    *)
(* element of O_k of P-valuation 1, by choice).                             *)

let hecke_generator = new_definition
 `hecke_generator (k:A ring) (P:A->bool) =
        finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P
           (ring_mat2
             (finite_adele_map (ring_of_integers k,k) I
               (@w. w IN ring_carrier(ring_of_integers k) /\
                    ~(w = ring_0 k) /\
                    dedekind_valuation (ring_of_integers k,k) I P w = &1) P)
             (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_1
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)))))`;;

(* The kernel of the entrywise infinite part FST, any size N.               *)

let finite_adelic_gl_subgroup = new_definition
 `finite_adelic_gl_subgroup (k:A ring) =
        {g:adele^N^N |
         g IN group_carrier(general_linear_group(adele_ring k)) /\
         !i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
               ==> FST(g$i$j) = (if i = j then ring_1 (infinite_adele_ring k)
                                 else ring_0 (infinite_adele_ring k))}`;;

(* ------------------------------------------------------------------------- *)
(* A. The splice of a finite adele at P: components and carrier.             *)
(* ------------------------------------------------------------------------- *)

let ADELICGL2_FINITE_ADELE_EVAL = prove
 (`!(r:A ring) (x:finite_adele) q.
        x IN ring_carrier(finite_adele_ring r) /\
        prime_ideal r q /\ ~(q = {ring_0 r})
        ==> x q IN ring_carrier(fraction_ring(adic_completion_ring r q))`,
  ASM_SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT]);;

let ADELICGL2_FINITE_ADELE_CARTESIAN = prove
 (`!(r:A ring) (x:finite_adele).
        x IN ring_carrier(finite_adele_ring r)
        ==> x IN cartesian_product {q | prime_ideal r q /\ ~(q = {ring_0 r})}
                 (\q. ring_carrier(fraction_ring(adic_completion_ring r q)))`,
  SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM]);;

let ADELICGL2_RING_HOMOMORPHISM_EVAL = prove
 (`!(r:A ring) q.
        prime_ideal r q /\ ~(q = {ring_0 r})
        ==> ring_homomorphism
             (finite_adele_ring r,fraction_ring(adic_completion_ring r q))
             (\x:finite_adele. x q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_ring] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RESTRICTED_PRODUCT_PROJECTION]);;

let FINITE_ADELE_SPLICE_COMPONENT = prove
 (`!(r:A ring) (P:A->bool)
   (a:finite_adele)
   (t:adic_number) q.
        prime_ideal r q /\ ~(q = {ring_0 r})
        ==> finite_adele_splice r P a t q = (if q = P then t else a q)`,
  SIMP_TAC[finite_adele_splice; RESTRICTION; IN_ELIM_THM]);;

let FINITE_ADELE_SPLICE_IN_CARRIER = prove
 (`!(r:A ring) (P:A->bool)
   (a:finite_adele)
   (t:adic_number).
        a IN ring_carrier(finite_adele_ring r) /\
        t IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> finite_adele_splice r P a t IN
            ring_carrier(finite_adele_ring r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
              STRIP_ASSUME_TAC(REWRITE_RULE[FINITE_ADELE_RING; IN_ELIM_THM] th))
   ASSUME_TAC) THEN
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; finite_adele_splice;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ADELICGL2_FINITE_ADELE_EVAL];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `(P:A->bool) INSERT
      {q | prime_ideal r q /\ ~(q = {ring_0 r}) /\
           ~((a:finite_adele) q IN
             IMAGE (ring_fractionate (adic_completion_ring r q)
                     {x | ring_regular (adic_completion_ring r q) x})
                   (ring_carrier(adic_completion_ring r q)))}` THEN
    ASM_SMT_TAC[FINITE_INSERT; RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* B. Matrices over A_f are equal iff all their components are; over A_k iff *)
(* their archimedean and finite parts are.                                   *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_MATRIX_EQ = prove
 (`!(r:A ring)
   (m1:finite_adele^N^M) m2.
        ring_matrix (finite_adele_ring r) m1 /\
        ring_matrix (finite_adele_ring r) m2
        ==> (m1 = m2 <=>
             !q. prime_ideal r q /\ ~(q = {ring_0 r})
                 ==> ring_matrix_map (\x. x q) m1 =
                     ring_matrix_map (\x. x q) m2)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL [SIMP_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  EXISTS_TAC `{q:A->bool | prime_ideal r q /\ ~(q = {ring_0 r})}` THEN
  EXISTS_TAC
   `\q:A->bool. ring_carrier(fraction_ring(adic_completion_ring r q))` THEN
  ASM_SMT_TAC[ADELICGL2_FINITE_ADELE_CARTESIAN; ring_matrix;
    RING_MATRIX_MAP_COMPONENT]);;

let ADELICGL2_FINITE_ADELE_MATRIX_EQ_IMP = prove
 (`!(r:A ring)
   (m1:finite_adele^N^M) m2.
        ring_matrix (finite_adele_ring r) m1 /\
        ring_matrix (finite_adele_ring r) m2 /\
        (!q. prime_ideal r q /\ ~(q = {ring_0 r})
             ==> ring_matrix_map (\x. x q) m1 = ring_matrix_map (\x. x q) m2)
        ==> m1 = m2`,
  SMT_TAC[FINITE_ADELE_MATRIX_EQ]);;

let RING_MATRIX_MAP_FST_SND_EQ = prove
 (`!(m1:(A#B)^N^M) m2.
        m1 = m2 <=>
        ring_matrix_map FST m1 = ring_matrix_map FST m2 /\
        ring_matrix_map SND m1 = ring_matrix_map SND m2`,
  ASM_SMT_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* C. The local embedding GL_N(K_P) -> GL_N(A_f): components, a              *)
(* group homomorphism.                                                       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_GL_EMBEDDING_COMPONENT = prove
 (`!(r:A ring) (P:A->bool)
   (g:adic_number^N^N) q.
        prime_ideal r q /\ ~(q = {ring_0 r})
        ==> ring_matrix_map (\x. x q) (local_gl_embedding r P g) =
            (if q = P then g
             else ring_matrix_1 (fraction_ring(adic_completion_ring r q)))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; local_gl_embedding; LAMBDA_BETA;
               FINITE_ADELE_SPLICE_COMPONENT; ring_matrix_1] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM]);;

let ADELICGL2_EVAL_MATRIX = prove
 (`(!(r:A ring) q
     (m1:finite_adele^N^N)
     (m2:finite_adele^N^N).
        prime_ideal r q /\ ~(q = {ring_0 r}) /\
        ring_matrix (finite_adele_ring r) m1 /\
        ring_matrix (finite_adele_ring r) m2
        ==> ring_matrix_map (\x. x q)
              (ring_matrix_mul (finite_adele_ring r) m1 m2) =
            ring_matrix_mul (fraction_ring(adic_completion_ring r q))
              (ring_matrix_map (\x. x q) m1) (ring_matrix_map (\x. x q) m2)) /\
   (!(r:A ring) q.
        prime_ideal r q /\ ~(q = {ring_0 r})
        ==> ring_matrix_map
             (\x:finite_adele. x q)
             (ring_matrix_1 (finite_adele_ring r)
               :finite_adele^N^N) =
            ring_matrix_1 (fraction_ring(adic_completion_ring r q)))`,
  ASM_SMT_TAC[RING_MATRIX_MAP_MUL; RING_MATRIX_MAP_1;
    ADELICGL2_RING_HOMOMORPHISM_EVAL]);;

let ADELICGL2_FST_SND_MATRIX = prove
 (`(!(k:A ring)
     (m1:adele^N^N)
     (m2:adele^N^N).
        ring_matrix (adele_ring k) m1 /\ ring_matrix (adele_ring k) m2
        ==> ring_matrix_map FST (ring_matrix_mul (adele_ring k) m1 m2) =
            ring_matrix_mul (infinite_adele_ring k)
              (ring_matrix_map FST m1) (ring_matrix_map FST m2) /\
            ring_matrix_map SND (ring_matrix_mul (adele_ring k) m1 m2) =
            ring_matrix_mul (finite_adele_ring(ring_of_integers k))
              (ring_matrix_map SND m1) (ring_matrix_map SND m2)) /\
   (!k:A ring.
        ring_matrix_map FST
         (ring_matrix_1 (adele_ring k)
           :adele^N^N) =
        ring_matrix_1 (infinite_adele_ring k) /\
        ring_matrix_map SND
         (ring_matrix_1 (adele_ring k)
           :adele^N^N) =
        ring_matrix_1 (finite_adele_ring(ring_of_integers k)))`,
  ASM_SMT_TAC[adele_ring; RING_MATRIX_MAP_MUL; RING_MATRIX_MAP_1;
    RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND]);;

let ADELICGL2_RING_UNIT_DET_RINV = prove
 (`!r (m:A^N^N) m'.
        ring_matrix r m /\ ring_matrix r m' /\
        ring_matrix_mul r m m' = ring_matrix_1 r
        ==> ring_unit r (ring_matrix_det r m)`,
  ASM_SMT_TAC[ring_unit; RING_MATRIX_DET; RING_MATRIX_DET_MUL;
    RING_MATRIX_DET_1]);;

let ADELICGL2_LGE_RING_MATRIX = prove
 (`!(r:A ring) (P:A->bool) (g:adic_number^N^N).
        ring_matrix (fraction_ring(adic_completion_ring r P)) g
        ==> ring_matrix (finite_adele_ring r) (local_gl_embedding r P g)`,
  ASM_SMT_TAC[ring_matrix; local_gl_embedding; LAMBDA_BETA;
    FINITE_ADELE_SPLICE_IN_CARRIER; RING_0; RING_1]);;

let ADELICGL2_LGE_MUL = prove
 (`!(r:A ring) (P:A->bool) (g:adic_number^N^N) h.
        ring_matrix (fraction_ring(adic_completion_ring r P)) g /\
        ring_matrix (fraction_ring(adic_completion_ring r P)) h
        ==> local_gl_embedding r P
             (ring_matrix_mul (fraction_ring(adic_completion_ring r P)) g h) =
            ring_matrix_mul (finite_adele_ring r)
             (local_gl_embedding r P g) (local_gl_embedding r P h)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ADELICGL2_FINITE_ADELE_MATRIX_EQ_IMP THEN
  EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; ADELICGL2_LGE_RING_MATRIX] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ADELICGL2_EVAL_MATRIX; ADELICGL2_LGE_RING_MATRIX;
               LOCAL_GL_EMBEDDING_COMPONENT] THEN
  ASM_SMT_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_1]);;

let ADELICGL2_LGE_1 = prove
 (`!(r:A ring) (P:A->bool).
        local_gl_embedding r P
         (ring_matrix_1 (fraction_ring(adic_completion_ring r P))
            :adic_number^N^N) =
        ring_matrix_1 (finite_adele_ring r)`,
  ASM_SMT_TAC[ADELICGL2_FINITE_ADELE_MATRIX_EQ_IMP; RING_MATRIX_1;
    ADELICGL2_LGE_RING_MATRIX; ADELICGL2_EVAL_MATRIX;
    LOCAL_GL_EMBEDDING_COMPONENT]);;

let GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING = prove
 (`!(r:A ring) (P:A->bool).
        group_homomorphism
         (general_linear_group(fraction_ring(adic_completion_ring r P))
            :(adic_number^N^N)group,
          general_linear_group(finite_adele_ring r))
         (local_gl_embedding r P)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[ADELICGL2_LGE_RING_MATRIX; ADELICGL2_RING_UNIT_DET_RINV;
    RING_MATRIX_INV; ADELICGL2_LGE_MUL; RING_MATRIX_MUL_RINV;
    ADELICGL2_LGE_1]);;

(* ------------------------------------------------------------------------- *)
(* D. The finite embedding GL_N(A_f) -> GL_N(A_k): a group monomorphism      *)
(* with image the finite adelic subgroup.                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_GL_EMBEDDING_COMPONENTS = prove
 (`!(k:A ring)
   (g:finite_adele^N^N).
        ring_matrix_map FST (finite_gl_embedding k g) =
        ring_matrix_1 (infinite_adele_ring k) /\
        ring_matrix_map SND (finite_gl_embedding k g) = g`,
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; finite_gl_embedding;
           ring_matrix_1; LAMBDA_BETA]);;

let ADELICGL2_FGE_RING_MATRIX = prove
 (`!(k:A ring)
   (g:finite_adele^N^N).
        ring_matrix (finite_adele_ring(ring_of_integers k)) g
        ==> ring_matrix (adele_ring k) (finite_gl_embedding k g)`,
  ASM_SMT_TAC[ring_matrix; adele_ring; PROD_RING; IN_CROSS; finite_gl_embedding;
    LAMBDA_BETA; RING_0; RING_1]);;

let ADELICGL2_FGE_MUL = prove
 (`!(k:A ring)
   (g:finite_adele^N^N) h.
        ring_matrix (finite_adele_ring(ring_of_integers k)) g /\
        ring_matrix (finite_adele_ring(ring_of_integers k)) h
        ==> finite_gl_embedding k
             (ring_matrix_mul (finite_adele_ring(ring_of_integers k)) g h) =
            ring_matrix_mul (adele_ring k)
             (finite_gl_embedding k g) (finite_gl_embedding k h)`,
  ASM_SMT_TAC[RING_MATRIX_MAP_FST_SND_EQ; ADELICGL2_FST_SND_MATRIX;
    ADELICGL2_FGE_RING_MATRIX; FINITE_GL_EMBEDDING_COMPONENTS;
    RING_MATRIX_MUL_LID; RING_MATRIX_1]);;

let ADELICGL2_FGE_1 = prove
 (`!k:A ring.
        finite_gl_embedding k
         (ring_matrix_1 (finite_adele_ring(ring_of_integers k))
            :finite_adele^N^N) =
        ring_matrix_1 (adele_ring k)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS; ADELICGL2_FST_SND_MATRIX]);;

let GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING = prove
 (`!(k:A ring).
        group_monomorphism
         (general_linear_group(finite_adele_ring(ring_of_integers k))
            :(finite_adele^N^N)group,
          general_linear_group(adele_ring k))
         (finite_gl_embedding k)`,
  GEN_TAC THEN
  SIMP_TAC[group_monomorphism; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
    GENERAL_LINEAR_GROUP; IN_ELIM_THM; ADELICGL2_FGE_MUL;
    ADELICGL2_FGE_RING_MATRIX] THEN
  ASM_SMT_TAC[ADELICGL2_RING_UNIT_DET_RINV; ADELICGL2_FGE_RING_MATRIX;
    RING_MATRIX_INV; ADELICGL2_FGE_MUL; RING_MATRIX_MUL_RINV; ADELICGL2_FGE_1;
    FINITE_GL_EMBEDDING_COMPONENTS]);;

let ADELICGL2_SND_GL = prove
 (`!(k:A ring)
   (g:adele^N^N).
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_map SND g IN
            group_carrier(general_linear_group
                           (finite_adele_ring(ring_of_integers k)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`infinite_adele_ring(k:A ring)`;
                 `finite_adele_ring(ring_of_integers(k:A ring))`]
                RING_HOMOMORPHISM_SND) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_RING_MATRIX_MAP) THEN
  REWRITE_TAC[GSYM adele_ring; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

let IMAGE_FINITE_GL_EMBEDDING = prove
 (`!(k:A ring).
        IMAGE (finite_gl_embedding k)
              (group_carrier
                (general_linear_group(finite_adele_ring(ring_of_integers k))
                  :(finite_adele^N^N)
                   group)) =
        finite_adelic_gl_subgroup k`,
  GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; finite_adelic_gl_subgroup; IN_ELIM_THM] THEN
  X_GEN_TAC `g:adele^N^N` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `h:finite_adele^N^N` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING) THEN
      ASM_SIMP_TAC[group_monomorphism; GROUP_HOMOMORPHISM; SUBSET;
        FORALL_IN_IMAGE];
      SIMP_TAC[finite_gl_embedding; LAMBDA_BETA]];
    ASM_SMT_TAC[ADELICGL2_SND_GL; FINITE_GL_EMBEDDING_COMPONENTS; CART_EQ;
      RING_MATRIX_MAP_COMPONENT; ring_matrix_1; LAMBDA_BETA]]);;

(* ------------------------------------------------------------------------- *)
(* E. The Hecke generator diag(w, 1) at P: in GL_2(A_k) and in the finite    *)
(* adelic subgroup. The uniformizer w is proved to exist inline (the proof   *)
(* of NUMBER_FIELD_VALUATION_UNIFORMIZER of ANT/nf_valuation.ml, which is    *)
(* not cited here).                                                          *)
(* ------------------------------------------------------------------------- *)

let ADELICGL2_FGE_LGE_GL = prove
 (`!(k:A ring) (P:A->bool) (m:adic_number^N^N).
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P m)
            IN group_carrier(general_linear_group(adele_ring k)) /\
            finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P m)
            IN finite_adelic_gl_subgroup k`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING; GROUP_HOMOMORPHISM;
    GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING; group_monomorphism;
    IMAGE_FINITE_GL_EMBEDDING; FUN_IN_IMAGE]);;

let ADELICGL2_HECKE_MAT_GL = prove
 (`!(k:A ring) (P:A->bool) w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k)
        ==> ring_mat2 (finite_adele_map (ring_of_integers k,k) I w P)
             (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
             (ring_1
               (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
            IN group_carrier(general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (finite_adele_map (ring_of_integers k,k) I (w:A) P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) P)`;
      `\x:finite_adele. x P`;
      `finite_adele_map (ring_of_integers k,k) I (w:A)`]
     RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[ADELICGL2_RING_HOMOMORPHISM_EVAL; RING_UNIT_HOMOMORPHIC_IMAGE;
      RING_HOMOMORPHISM_FINITE_ADELE_MAP; RING_OF_INTEGERS_FRACTION_FIELD;
      FIELD_UNIT; NUMBER_FIELD_IMP_FIELD; RING_OF_INTEGERS_SUBSET;
        RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_UNIT_IN_CARRIER; IN_GENERAL_LINEAR_GROUP_MAT2; RING_0;
    RING_1; RING_MUL_RID; RING_MUL_LZERO; RING_SUB_RZERO]);;

let HECKE_GENERATOR = prove
 (`!(k:A ring) (P:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> hecke_generator k P IN
            group_carrier(general_linear_group(adele_ring k)) /\
            hecke_generator k P IN finite_adelic_gl_subgroup k`,
  ASM_SMT_TAC[hecke_generator; ADELICGL2_FGE_LGE_GL; ADELICGL2_HECKE_MAT_GL;
    NUMBER_FIELD_VALUATION_UNIFORMIZER]);;
