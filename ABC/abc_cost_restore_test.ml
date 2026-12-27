(* ========================================================================= *)
(* The error of one test as a routed tensor (section 12.1). The test at A    *)
(* feeds the packet input into a wire; at T it applies the decoder using     *)
(* that wire and the probe row. For any stack on which the decoder is        *)
(* robust, the test error is the routing of the same stacked tail tensor     *)
(* (ABC_COST_RESTORE_TEST_ERROR).                                            *)
(*                                                                           *)
(*   abc_cost_restore_is_stack r n alpha X delta labs tags H d m l R P U     *)
(*                                       U is the stack of R, P along m, l   *)
(*   abc_cost_restore_feed r n vs bs f   the feed into the wire              *)
(*   abc_cost_restore_read_kernel n D    the decoder D read as a kernel      *)
(*   ABC_COST_RESTORE_IS_STACK_ZERO      0 is the stack of R and P = 0       *)
(*   ABC_COST_RESTORE_TEST_ERROR         the test error as a routed tensor   *)
(*                                                                           *)
(* Encoding (ABC/abc_cost_restore_route.ml, ABC/abc_cost_restore_decoder.ml, *)
(* ABC/abc_cost_tail.ml, ABC/abc_cost_focus_act.ml).                         *)
(* - Tensor side: the index sets alpha, X, delta, B, V, H, d, labs, tags     *)
(*   are formats (sets of idx); the n-tuples over a format t are ixpow t n   *)
(*   (codes ixfun {t | t < n} w). The stack index                            *)
(*   ((a, x, (i, j, y, kk), e), rr) is ixpair (ixpair a (ixpair x (ixpair    *)
(*   (ixpair i (ixpair j (ixpair y kk))) e))) rr. The tuple of the values    *)
(*   of m on the entries of x (a code in ixpow alpha n) is                   *)
(*   ixfun {t | t < n} (\t. m (ixapp {t | t < n} x t)).                      *)
(* - Matrix side (conventions of ABC/abc_decoder_decode.ml): the decoders    *)
(*   are D:(num->idx)->(num->idx)#idx->(num->idx)#idx->A, indexed by the     *)
(*   functions of cartesian_product {t | t < n} (\t. X) (HOL pairs with H);  *)
(*   tensor codes are read as such functions by abc_cost_tail_word n. The    *)
(*   matrices f a (a in alpha) and g i t c (i in labs, t < n, c in delta)    *)
(*   are given by f:idx->idx->idx->A and g:idx->num->idx->idx->idx->A, the   *)
(*   matrix proj is proj:idx->idx->A, and the matrices P i j, Q i j (i in    *)
(*   labs, j in tags) are given by P, Q:idx->idx->idx->idx->A.               *)
(* - abc_cost_restore_is_stack quantifies over the formats.                  *)
(* - ABC_COST_RESTORE_TEST_ERROR: the equality holds on the target format    *)
(*   of the routing (ABC/abc_cost_restore_route.ml); abc_cost_act at         *)
(*   abc_cost_restore_feed and abc_cost_restore_read_kernel sums over the    *)
(*   wire ixpow V n and the rows H; in abc_cost_restore_route the decoder    *)
(*   is read at abc_cost_tail_word codes. The typing (values of m, l,        *)
(*   entries of R, P, Q, f, g, proj, D in the carrier) is explicit, with     *)
(*   field r. All nine formats are FINITE.                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_restore_decoder.ml";;
needs "ABC/abc_cost_restore_route.ml";;
needs "ABC/abc_cost_focus_act.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_cost_restore_is_stack = new_definition
 `abc_cost_restore_is_stack (r:A ring) (n:num) (alpha:idx->bool)
       (X:idx->bool) (delta:idx->bool) (labs:idx->bool) (tags:idx->bool)
       (H:idx->bool) (d:idx->bool) (m:idx->idx) (l:idx->idx)
       (R:idx->num->idx->idx->A) (P:idx->idx->idx->idx->A) (U:idx->A) <=>
    !a x i j y kk e rr.
        a IN ixpow alpha n /\ x IN ixpow X n /\ i IN labs /\ j IN tags /\
        y IN ixpow X n /\ kk IN d /\ e IN ixpow delta n /\ rr IN H
        ==> U (ixpair (ixpair a (ixpair x
                 (ixpair (ixpair i (ixpair j (ixpair y kk))) e))) rr) =
            if a = ixfun {t | t < n} (\t. m (ixapp {t | t < n} x t)) /\
               e = ixfun {t | t < n} (\t. l (ixapp {t | t < n} y t))
            then ring_mul r
                   (ring_product r {t | t < n}
                      (\t. R i t (ixapp {t | t < n} y t)
                                 (ixapp {t | t < n} x t)))
                   (P i j rr kk)
            else ring_0 r`;;

let abc_cost_restore_feed = new_definition
 `abc_cost_restore_feed (r:A ring) (n:num) (vs:idx->bool) (bs:idx->bool)
       (f:idx->idx->idx->A) (z:idx) (p:idx) (v:idx) =
    tr_matrix_approx_pi_kronecker r {j | j < n} (\j. vs) (\j. bs)
      (\j. f (ixapp {j | j < n} (ixfst(ixfst z)) j))
      (abc_cost_tail_word n v) (abc_cost_tail_word n p)`;;

let abc_cost_restore_read_kernel = new_definition
 `abc_cost_restore_read_kernel (n:num)
       (D:(num->idx)->(num->idx)#idx->(num->idx)#idx->A)
       (z:idx) (q:idx) (v:idx) (rr:idx) =
    D (abc_cost_tail_word n (ixsnd(ixsnd(ixsnd(ixfst z)))))
      (abc_cost_tail_word n q,ixsnd z) (abc_cost_tail_word n v,rr)`;;

let ABC_COST_RESTORE_IS_STACK_ZERO = prove
 (`!(r:A ring) n alpha X delta labs tags H d m l R.
        abc_cost_restore_is_stack r n alpha X delta labs tags H d m l R
          (\i j h kk. ring_0 r) (\z. ring_0 r)`,
  ASM_SMT_TAC[abc_cost_restore_is_stack; RING_MUL_RZERO; RING_PRODUCT]);;

let ABC_COST_RESTORE_WORD_SUM_LEMMA = prove
 (`!(r:A ring) n (V:idx->bool) (G:(num->idx)->A).
        ring_sum r (ixpow V n) (\w. G (abc_cost_tail_word n w)) =
        ring_sum r (cartesian_product {j | j < n} (\j. V)) G`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `cartesian_product {j | j < n} (\j. V) =
    IMAGE (abc_cost_tail_word n) (ixpow V n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[ABC_COST_TAIL_WORD_IXFUN;
      RESTRICTION_UNIQUE_ALT; IN_CARTESIAN_PRODUCT; ixpow;
      TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; ABC_COST_TAIL_WORD];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_IMAGE; ABC_COST_TAIL_WORD; o_DEF]);;

let ABC_COST_RESTORE_TAIL_ENTRY_LEMMA = prove
 (`!(r:A ring) n (vs:K->bool) (bs:L->bool) beta f g v p.
        v IN cartesian_product {j | j < n} (\j. vs) /\
        p IN cartesian_product {j | j < n} (\j. bs)
        ==> abc_cost_tail r n vs bs beta f g v p IN ring_carrier r`,
  SIMP_TAC[abc_cost_tail; RMATRIX_SUM_COMPONENT; RING_SUM]);;

let ABC_COST_RESTORE_NESTED_LMUL_LEMMA = prove
 (`!(r:A ring) (W:K->bool) (H:L->bool) c G.
        FINITE W /\ FINITE H /\ c IN ring_carrier r /\
        (!w h. w IN W /\ h IN H ==> G w h IN ring_carrier r)
        ==> ring_sum r W (\w. ring_sum r H (\h. ring_mul r c (G w h))) =
            ring_mul r c (ring_sum r W (\w. ring_sum r H (\h. G w h)))`,
  ASM_SMT_TAC[RING_SUM_LMUL; RING_SUM; RING_SUM_EQ]);;

let ABC_COST_RESTORE_TEST_ALG_LEMMA = prove
 (`!(r:A ring) (W:K->bool) (H:L->bool) DD PK TLx P c qq u.
        FINITE W /\ FINITE H /\
        c IN ring_carrier r /\ qq IN ring_carrier r /\ u IN ring_carrier r /\
        (!w h. w IN W /\ h IN H ==> DD w h IN ring_carrier r) /\
        (!h. h IN H ==> P h IN ring_carrier r) /\
        (!w. w IN W ==> PK w IN ring_carrier r /\ TLx w IN ring_carrier r) /\
        ring_sum r W (\w. ring_sum r H
           (\h. ring_mul r (DD w h) (ring_mul r (PK w) (P h)))) =
        ring_add r (ring_mul r u qq)
          (ring_sum r W (\w. ring_sum r H
             (\h. ring_mul r (DD w h) (ring_mul r (TLx w) (P h)))))
        ==> ring_sub r
              (ring_sum r W (\w. ring_sum r H
                 (\h. ring_mul r (DD w h)
                        (ring_mul r (PK w) (ring_mul r c (P h))))))
              (ring_mul r (ring_mul r c qq) u) =
            ring_sum r W (\w. ring_sum r H
              (\h. ring_mul r (DD w h)
                     (ring_mul r (ring_mul r c (TLx w)) (P h))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum (r:A ring) (W:K->bool) (\w. ring_sum r (H:L->bool)
       (\h. ring_mul r ((DD:K->L->A) w h)
              (ring_mul r ((PK:K->A) w) (ring_mul r c ((P:L->A) h))))) =
    ring_sum r W (\w. ring_sum r H
       (\h. ring_mul r c (ring_mul r (DD w h) (ring_mul r (PK w) (P h))))) /\
    ring_sum r W (\w. ring_sum r H
       (\h. ring_mul r (DD w h)
              (ring_mul r (ring_mul r c ((TLx:K->A) w)) (P h)))) =
    ring_sum r W (\w. ring_sum r H
       (\h. ring_mul r c (ring_mul r (DD w h) (ring_mul r (TLx w) (P h)))))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `w:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `h:L` THEN DISCH_TAC THEN
    REWRITE_TAC[] THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul r d (ring_mul r p (ring_mul r c x)) =
        ring_mul r c (ring_mul r d (ring_mul r p x)):A`);
      MATCH_MP_TAC(RING_RULE
       `ring_mul r d (ring_mul r (ring_mul r c t) x) =
        ring_mul r c (ring_mul r d (ring_mul r t x)):A`)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_COST_RESTORE_NESTED_LMUL_LEMMA o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_COST_RESTORE_NESTED_LMUL_LEMMA o
    rand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  RING_TAC THEN
  ASM_REWRITE_TAC[RING_SUM]);;

let ABC_COST_RESTORE_ENTRY_LEMMA = prove
 (`!(r:A ring) n (V:idx->bool) (B:idx->bool) (H:idx->bool) (d:idx->bool)
    (dd:(num->idx)#idx->(num->idx)#idx->A) (a:(num->idx)->(num->idx)->A)
    (P:idx->idx->A) q rr p kk.
        FINITE V /\ FINITE H /\
        q IN cartesian_product {j | j < n} (\j. B) /\ rr IN H /\
        p IN cartesian_product {j | j < n} (\j. B) /\ kk IN d /\
        dd IN rmatrix r (cartesian_product {j | j < n} (\j. B) CROSS H)
                        (cartesian_product {j | j < n} (\j. V) CROSS H) /\
        (!v. v IN cartesian_product {j | j < n} (\j. V)
             ==> a v p IN ring_carrier r) /\
        (!h. h IN H ==> P h kk IN ring_carrier r)
        ==> rmatrix_mul r (cartesian_product {j | j < n} (\j. B) CROSS H)
              (cartesian_product {j | j < n} (\j. V) CROSS H)
              (cartesian_product {j | j < n} (\j. B) CROSS d) dd
              (tr_matrix_kronecker r (cartesian_product {j | j < n} (\j. V))
                 (cartesian_product {j | j < n} (\j. B)) H d a P)
              (q,rr) (p,kk) =
            ring_sum r (ixpow V n)
              (\w. ring_sum r H
                 (\h. ring_mul r (dd (q,rr) (abc_cost_tail_word n w,h))
                        (ring_mul r (a (abc_cost_tail_word n w) p)
                                    (P h kk))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_RMATRIX]) THEN
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; IN_CROSS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_COST_RESTORE_RING_SUM_CROSS_LEMMA o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_COST_RESTORE_FINITE_CP_LEMMA; RING_MUL; IN_CROSS;
      TR_MATRIX_KRONECKER_COMPONENT];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM ABC_COST_RESTORE_WORD_SUM_LEMMA] THEN
  ASM_SMT_TAC[RING_SUM_EQ; TR_MATRIX_KRONECKER_COMPONENT; ABC_COST_TAIL_WORD]);;

let ABC_COST_RESTORE_IXAPP_LEMMA = prove
 (`!(X:idx->bool) n x t.
        x IN ixpow X n /\ t < n ==> ixapp {t | t < n} x t IN X`,
  MATCH_ACCEPT_TAC TR_BASIC_IXAPP_IN_IXPOW);;

let ABC_COST_RESTORE_SUB_ZERO_LEMMA = prove
 (`!(r:A ring) x y. x = ring_0 r /\ y = ring_0 r ==> ring_sub r x y = ring_0 r`,
  SIMP_TAC[RING_SUB_REFL; RING_0]);;

let ABC_COST_RESTORE_TEST_ALG2_LEMMA = prove
 (`!(r:A ring) (W:K->bool) (H:L->bool) DD PK TLx P qq u Z Y c.
        ring_sum r W (\w. ring_sum r H
           (\h. ring_mul r (DD w h) (ring_mul r (PK w) (P h)))) =
        ring_add r (ring_mul r u qq)
          (ring_sum r W (\w. ring_sum r H
             (\h. ring_mul r (DD w h) (ring_mul r (TLx w) (P h)))))
        ==> FINITE W /\ FINITE H /\
            c IN ring_carrier r /\ qq IN ring_carrier r /\
            u IN ring_carrier r /\
            (!w h. w IN W /\ h IN H ==> DD w h IN ring_carrier r) /\
            (!h. h IN H ==> P h IN ring_carrier r) /\
            (!w. w IN W
                 ==> PK w IN ring_carrier r /\ TLx w IN ring_carrier r) /\
            (!w h. w IN W /\ h IN H
                   ==> Z w h = ring_mul r (DD w h)
                                 (ring_mul r (PK w) (ring_mul r c (P h))) /\
                       Y (w,h) = ring_mul r (DD w h)
                                   (ring_mul r (ring_mul r c (TLx w)) (P h)))
            ==> ring_sub r (ring_sum r W (\w. ring_sum r H (\h. Z w h)))
                           (ring_mul r (ring_mul r c qq) u) =
                ring_sum r (W CROSS H) Y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum (r:A ring) (W:K->bool) (\w. ring_sum r (H:L->bool)
       (\h. (Z:K->L->A) w h)) =
    ring_sum r W (\w. ring_sum r H
       (\h. ring_mul r ((DD:K->L->A) w h)
              (ring_mul r ((PK:K->A) w) (ring_mul r c ((P:L->A) h)))))`
  SUBST1_TAC THENL [ASM_SMT_TAC[RING_SUM_EQ]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABC_COST_RESTORE_RING_SUM_CROSS_LEMMA o
    rand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (r:A ring) (W:K->bool) (\i. ring_sum r (H:L->bool)
       (\j. (Y:K#L->A) (i,j))) =
    ring_sum r W (\w. ring_sum r H
       (\h. ring_mul r ((DD:K->L->A) w h)
              (ring_mul r (ring_mul r c ((TLx:K->A) w)) ((P:L->A) h))))`
  SUBST1_TAC THENL [ASM_SMT_TAC[RING_SUM_EQ]; ALL_TAC] THEN
  MATCH_MP_TAC ABC_COST_RESTORE_TEST_ALG_LEMMA THEN ASM_REWRITE_TAC[]);;

let ABC_COST_RESTORE_TEST_ERROR = prove
 (`!(r:A ring) n (alpha:idx->bool) (X:idx->bool) (delta:idx->bool)
    (B:idx->bool) (V:idx->bool) (H:idx->bool) (d:idx->bool)
    (labs:idx->bool) (tags:idx->bool) m l R P Q f g beta proj D U U'.
        field r /\
        FINITE alpha /\ FINITE X /\ FINITE delta /\ FINITE B /\ FINITE V /\
        FINITE H /\ FINITE d /\ FINITE labs /\ FINITE tags /\
        (!x. x IN X ==> m x IN alpha /\ l x IN delta) /\
        (!i t y x. i IN labs /\ t < n /\ y IN X /\ x IN X
                   ==> R i t y x IN ring_carrier r) /\
        (!i j h kk. i IN labs /\ j IN tags /\ h IN H /\ kk IN d
                    ==> P i j h kk IN ring_carrier r /\
                        Q i j h kk IN ring_carrier r) /\
        (!a. a IN alpha ==> f a IN rmatrix r V B) /\
        (!i t c. i IN labs /\ t < n /\ c IN delta
                 ==> g i t c IN rmatrix r V B) /\
        proj IN rmatrix r B V /\
        (!e. e IN cartesian_product {t | t < n} (\t. delta)
             ==> D e IN rmatrix r
                          (cartesian_product {t | t < n} (\t. B) CROSS H)
                          (cartesian_product {t | t < n} (\t. V) CROSS H)) /\
        abc_cost_restore_is_stack r n alpha X delta labs tags H d m l R P U /\
        abc_cost_restore_is_stack r n alpha X delta labs tags H d m l R Q U' /\
        &0 <= beta /\
        (!a. a IN alpha ==> rmatrix_mul r B V B proj (f a) = rmatrix_1 r B) /\
        (!i t c. i IN labs /\ t < n /\ c IN delta
                 ==> rmatrix_mul r B V B proj (g i t c) = rmatrix_1 r B) /\
        (!e i j. e IN cartesian_product {t | t < n} (\t. delta) /\
                 i IN labs /\ j IN tags
                 ==> abc_cost_restore_robust r n B V H d beta (D e) proj
                       (\t. g i t (e t)) (P i j) (Q i j))
        ==> !z. z IN ixprod
                       (ixprod
                          (ixprod (ixpow alpha n)
                             (ixprod (ixpow X n)
                                (ixprod
                                   (ixprod labs
                                      (ixprod tags (ixprod (ixpow X n) d)))
                                   (ixpow delta n))))
                          H)
                       (ixprod (ixpow B n) (ixpow B n))
                ==> ring_sub r
                      (abc_cost_act r (ixpow V n) H
                         (abc_cost_restore_feed r n V B f)
                         (abc_cost_restore_read_kernel n D) U z)
                      (tr_tensor_tmul r U' (tr_tensor_wire r) z) =
                    abc_cost_restore_route r (ixpow V n) H
                      (\x. ixfun {t | t < n} (\t. m (ixapp {t | t < n} x t)))
                      (\y. ixfun {t | t < n} (\t. l (ixapp {t | t < n} y t)))
                      (abc_cost_tail_tensor r n V B beta m l R f g) P
                      (\e qh vh. D (abc_cost_tail_word n e)
                                   (abc_cost_tail_word n (FST qh),SND qh)
                                   (abc_cost_tail_word n (FST vh),SND vh))
                      z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MAP_EVERY (fun t -> X_GEN_TAC t THEN DISCH_TAC)
   [`a:idx`; `x:idx`; `i:idx`; `j:idx`; `y:idx`; `kk:idx`; `e:idx`;
    `rr:idx`; `p:idx`; `q:idx`] THEN
  REWRITE_TAC[ABC_COST_ACT_APPLY; ABC_COST_RESTORE_ROUTE_APPLY;
              tr_tensor_tmul; tr_tensor_wire; TR_BASIC_IXPAIR;
              abc_cost_restore_feed; abc_cost_restore_read_kernel] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`a:idx`; `x:idx`; `i:idx`; `j:idx`; `y:idx`; `kk:idx`; `e:idx`] o
   REWRITE_RULE[abc_cost_restore_is_stack]) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`a:idx`; `x:idx`; `i:idx`; `j:idx`; `y:idx`; `kk:idx`; `e:idx`] o
   REWRITE_RULE[abc_cost_restore_is_stack]) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `a = ixfun {t | t < (n:num)} (\t. (m:idx->idx) (ixapp {t | t < n} x t)) /\
    e = ixfun {t | t < n} (\t. (l:idx->idx) (ixapp {t | t < n} y t))` THENL
   [ALL_TAC;
    ASM_SMT_TAC[ABC_COST_RESTORE_SUB_ZERO_LEMMA; RING_SUM_EQ_0; RING_MUL_RZERO;
      ABC_COST_RESTORE_PI_KRONECKER_ENTRY_LEMMA; ABC_COST_TAIL_WORD;
      RING_MUL_LZERO; RING_0; RING_1; RMATRIX_ENTRY; IN_CROSS]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_SIMP_TAC[ABC_COST_TAIL_TENSOR_APPLY]
    THEN
  SUBGOAL_THEN
   `tr_matrix_approx_pi_kronecker (r:A ring) {j | j < n} (\j. (V:idx->bool))
      (\j. (B:idx->bool))
      (\j. (f:idx->idx->idx->A)
             (ixapp {j | j < n}
                (ixfun {t | t < n}
                   (\t. (m:idx->idx) (ixapp {t | t < (n:num)} (x:idx) t))) j)) =
    tr_matrix_approx_pi_kronecker r {j | j < n} (\j. V) (\j. B)
      (\t. f (m (ixapp {t | t < n} x t)))`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC TR_MATRIX_APPROX_PI_KRONECKER_ENTRIES_EQ THEN
    SIMP_TAC[TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_cost_tail (r:A ring) n (V:idx->bool) (B:idx->bool) beta
      (\j. (f:idx->idx->idx->A) ((m:idx->idx) (ixapp {j | j < n} (x:idx) j)))
      (\j. (g:idx->num->idx->idx->idx->A) (i:idx) j
             ((l:idx->idx) (ixapp {j | j < n} (y:idx) j))) =
    abc_cost_tail r n V B beta (\t. f (m (ixapp {t | t < n} x t)))
      (\t. g i t (abc_cost_tail_word n
                    (ixfun {t | t < n} (\t. l (ixapp {t | t < n} y t))) t))`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC ABC_COST_RESTORE_TAIL_CONG_LEMMA THEN
    SIMP_TAC[ABC_COST_TAIL_WORD_IXFUN; RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`abc_cost_tail_word n
       (ixfun {t | t < n} (\t. (l:idx->idx) (ixapp {t | t < n} (y:idx) t)))`;
    `i:idx`; `j:idx`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ABC_COST_TAIL_WORD]; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o INST
   [`\t. (f:idx->idx->idx->A)
           ((m:idx->idx) (ixapp {t | t < (n:num)} (x:idx) t))`,
    `minus:num->idx->idx->A`] o
   PART_MATCH (last o conjuncts o lhand) ABC_COST_RESTORE_DECODE_MINUS o
   concl) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABC_COST_TAIL_WORD; ABC_COST_TAIL_WORD_IXFUN; RESTRICTION;
      IN_ELIM_THM; ABC_COST_RESTORE_IXAPP_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abc_cost_tail_word n q = abc_cost_tail_word n p <=> p = q`
  ASSUME_TAC THENL [ASM_SMT_TAC[ABC_COST_TAIL_WORD];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `abc_cost_tail_word n p,(kk:idx)` o
             C AP_THM `abc_cost_tail_word n q,(rr:idx)`) THEN
  DISCH_THEN(fun th -> W(fun (asl,_) -> MP_TAC(SIMP_RULE
    (map snd asl @
     [ABC_COST_RESTORE_ENTRY_LEMMA; RMATRIX_ADD_COMPONENT;
      TR_MATRIX_KRONECKER_COMPONENT; RMATRIX_1_COMPONENT; IN_CROSS;
      ABC_COST_TAIL_WORD; ABC_COST_RESTORE_PI_KRONECKER_ENTRY_LEMMA;
      ABC_COST_RESTORE_TAIL_ENTRY_LEMMA]) th))) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP ABC_COST_RESTORE_TEST_ALG2_LEMMA) THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXPOW; RING_PRODUCT; ABC_COST_TAIL_WORD;
    ABC_COST_RESTORE_PI_KRONECKER_ENTRY_LEMMA; ABC_COST_RESTORE_TAIL_ENTRY_LEMMA;
    RING_0; RING_1; RMATRIX_ENTRY; IN_CROSS]);;
