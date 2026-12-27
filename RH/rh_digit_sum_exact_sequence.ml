(* ========================================================================= *)
(* Successive sharing along a short exact sequence A -> B -> C of finite     *)
(* abelian groups. Sharing x + f y in B (y in an independent context) costs  *)
(* at least sharing g x in C, then sharing u + y in A, where the carry u     *)
(* depends only on the shares of the first read.                             *)
(*                                                                           *)
(*   RH_DIGIT_SUM_EXISTS_CARRY_READ_COST_LE    the statement above           *)
(*                                                                           *)
(* Encoding (RH/rh_read_finite_read.ml, RH/rh_label_read.ml).                *)
(*  - The groups A, B, C are abelian idx groups ga, gb, gc with FINITE       *)
(*    carriers; the maps of the sequence are group homomorphisms             *)
(*    f, g:idx->idx; f is injective on the carrier of ga, g is surjective    *)
(*    as IMAGE g (carrier gb) = carrier gc, and exactness is: for b in the   *)
(*    carrier of gb, g b is the identity iff b is f a for some a in the      *)
(*    carrier of ga.                                                         *)
(*  - The cold price is P, over a field k:A ring (rh_cold_price k P). The    *)
(*    index set is a FINITE nonempty set J:I->bool with FINITE (s i) on J.   *)
(*  - The views V and W have FINITE nonempty carriers; the signals are       *)
(*    x, y:idx->idx with values in the carriers of gb and ga. The product    *)
(*    of the views is rh_view_prod V W (labels ixpair codes, with the        *)
(*    components ixfst and ixsnd); the signal g x is \e. g (x e); the first  *)
(*    read is rh_view_read J gc V (\e. g (x e)) s, whose labels are          *)
(*    rh_shares J gc (rh_view_carrier V) (\e. g (x e)).                      *)
(*  - The carry is u:idx->idx with values in the carrier of ga on the        *)
(*    shares (a conclusion).                                                 *)
(*  - The lemmas RH_DIGIT_SUM_EXACT_SEQUENCE_... are internal.               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_read_finite_read.ml";;
needs "RH/rh_label_centered_price.ml";;
needs "RH/rh_read_cost_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_DIGIT_SUM_EXACT_SEQUENCE_HOM_SUM = prove
 (`!(G:idx group) (H:idx group) (f:idx->idx) (k:B->bool) (p:B->idx).
        abelian_group G /\ abelian_group H /\ group_homomorphism (G,H) f /\
        FINITE k /\ (!i. i IN k ==> p i IN group_carrier G)
        ==> f (group_sum G k p) = group_sum H k (\i. f (p i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_SUM_HOMOMORPHIC_IMAGE; FINITE_RESTRICT; o_DEF]);;

let RH_DIGIT_SUM_EXACT_SEQUENCE_HOM_IN = prove
 (`!(G:idx group) (H:idx group) f.
        group_homomorphism (G,H) f
        ==> !x. x IN group_carrier G ==> f x IN group_carrier H`,
  SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let RH_DIGIT_SUM_EXACT_SEQUENCE_CARD = prove
 (`!(ga:idx group) (gb:idx group) (gc:idx group) (f:idx->idx) (g:idx->idx).
        FINITE (group_carrier ga) /\ FINITE (group_carrier gb) /\
        FINITE (group_carrier gc) /\
        group_homomorphism (ga,gb) f /\ group_homomorphism (gb,gc) g /\
        (!a a'. a IN group_carrier ga /\ a' IN group_carrier ga /\ f a = f a'
                ==> a = a') /\
        IMAGE g (group_carrier gb) = group_carrier gc /\
        (!b. b IN group_carrier gb
             ==> (g b = group_id gc <=>
                  ?a. a IN group_carrier ga /\ f a = b))
        ==> CARD (group_carrier gb) =
            CARD (group_carrier ga) * CARD (group_carrier gc)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gb:idx group`; `gc:idx group`; `g:idx->idx`]
    CARD_EQ_GROUP_IMAGE_KERNEL) THEN
  ASM_REWRITE_TAC[group_image] THEN
  SUBGOAL_THEN `group_kernel (gb,gc) (g:idx->idx) =
                IMAGE (f:idx->idx) (group_carrier (ga:idx group))`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_MESON_TAC[RH_DIGIT_SUM_EXACT_SEQUENCE_HOM_IN];
    ALL_TAC] THEN
  ASM_SMT_TAC[mul_c; CROSS; CARD_EQ_CARD; FINITE_CROSS; FINITE_IMAGE; CARD_CROSS;
    CARD_IMAGE_INJ]);;

let RH_DIGIT_SUM_EXACT_SEQUENCE_LIFT = prove
 (`!(gb:idx group) (gc:idx group) (g:idx->idx).
        IMAGE g (group_carrier gb) = group_carrier gc
        ==> ?lf. !c. c IN group_carrier gc
                       ==> lf c IN group_carrier gb /\ g (lf c) = c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN
  ASM_SMT_TAC[IN_IMAGE]);;

let RH_DIGIT_SUM_EXACT_SEQUENCE_CARRY = prove
 (`!(ga:idx group) (gb:idx group) (gc:idx group) (f:idx->idx) (g:idx->idx)
    lf (J:I->bool) E (x:idx->idx) z.
        abelian_group gb /\ abelian_group gc /\
        group_homomorphism (gb,gc) g /\
        (!b. b IN group_carrier gb
             ==> (g b = group_id gc <=>
                  ?a. a IN group_carrier ga /\ f a = b)) /\
        (!c. c IN group_carrier gc
             ==> lf c IN group_carrier gb /\ g (lf c) = c) /\
        FINITE J /\ (!e. e IN E ==> x e IN group_carrier gb) /\
        z IN rh_shares J gc E (\e. g (x e))
        ==> ?a. a IN group_carrier ga /\
                f a = group_div gb (x (rh_shares_base z))
                        (group_sum gb J (\i. lf (rh_shares_part J z i)))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `FINITE (J:I->bool)` THEN
  ASM_SIMP_TAC[RH_SHARES_IN] THEN
  REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex")
    (MAP_EVERY ASSUME_TAC o butlast o CONJUNCTS)) THEN
  REMOVE_THEN "ex" (MP_TAC o SPEC
   `group_div gb ((x:idx->idx) (rh_shares_base z))
      (group_sum gb (J:I->bool) (\i. lf (rh_shares_part J z i)))`) THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`gb:idx group`; `gc:idx group`; `g:idx->idx`]
    GROUP_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th; GROUP_SUM]) THEN
  MP_TAC(ISPECL [`gb:idx group`; `gc:idx group`; `g:idx->idx`; `J:I->bool`;
                 `\i:I. (lf:idx->idx) (rh_shares_part J z i)`]
    RH_DIGIT_SUM_EXACT_SEQUENCE_HOM_SUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_DIV_REFL THEN
  ASM_MESON_TAC[RH_DIGIT_SUM_EXACT_SEQUENCE_HOM_IN]);;

let RH_DIGIT_SUM_EXACT_SEQUENCE_ABEL = prove
 (`!(G:idx group) s x y.
        abelian_group G /\ s IN group_carrier G /\ x IN group_carrier G /\
        y IN group_carrier G
        ==> group_mul G s (group_mul G (group_div G x s) y) =
            group_mul G x y`,
  ASM_SMT_TAC[group_div; ABELIAN_GROUP_MUL_AC; GROUP_INV; GROUP_MUL;
    GROUP_MUL_RINV; GROUP_MUL_LID]);;

let RH_DIGIT_SUM_EXACT_SEQUENCE_ZIP_IN = prove
 (`!(ga:idx group) (gb:idx group) (gc:idx group) (f:idx->idx) (g:idx->idx)
    lf (u:idx->idx) (J:I->bool) Ew Fw (x:idx->idx) (y:idx->idx) a.
        abelian_group ga /\ abelian_group gb /\ abelian_group gc /\
        group_homomorphism (ga,gb) f /\
        (!c. c IN group_carrier gc
             ==> lf c IN group_carrier gb /\ g (lf c) = c) /\
        FINITE J /\
        (!e. e IN Ew ==> x e IN group_carrier gb) /\
        (!e. e IN Fw ==> y e IN group_carrier ga) /\
        (!z. z IN rh_shares J gc Ew (\e. g (x e))
             ==> u z IN group_carrier ga /\
                 f (u z) = group_div gb (x (rh_shares_base z))
                             (group_sum gb J
                                (\i. lf (rh_shares_part J z i)))) /\
        a IN rh_shares J ga (ixprod (rh_shares J gc Ew (\e. g (x e))) Fw)
               (\ab. group_mul ga (u (ixfst ab)) (y (ixsnd ab)))
        ==> ixpair (ixpair (rh_shares_base (ixfst (rh_shares_base a)))
                           (ixsnd (rh_shares_base a)))
                   (ixfun J (\i. group_mul gb
                                   (lf (rh_shares_part J
                                          (ixfst (rh_shares_base a)) i))
                                   (f (rh_shares_part J a i))))
            IN rh_shares J gb (ixprod Ew Fw)
                 (\ab. group_mul gb (x (ixfst ab)) (f (y (ixsnd ab))))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u") MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV
   [MATCH_MP RH_SHARES_IN (ASSUME `FINITE (J:I->bool)`)] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN
  DISCH_THEN(X_CHOOSE_THEN `zc:idx` (X_CHOOSE_THEN `w:idx`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TR_BASIC_IXPAIR]) THEN
  REMOVE_THEN "u" (MP_TAC o SPEC `zc:idx`) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [MATCH_MP RH_SHARES_IN (ASSUME `FINITE (J:I->bool)`)]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  STRIP_TAC THEN REWRITE_TAC[TR_BASIC_IXPAIR; rh_shares; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`ixpair (rh_shares_base zc) w`;
    `\i:I. group_mul gb ((lf:idx->idx) (rh_shares_part J zc i))
                        ((f:idx->idx) (rh_shares_part J a i))`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_DIGIT_SUM_EXACT_SEQUENCE_HOM_IN) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXPAIR; GROUP_MUL; ABELIAN_GROUP_SUM_MUL;
    FINITE_RESTRICT] THEN
  MP_TAC(ISPECL [`ga:idx group`; `gb:idx group`; `f:idx->idx`; `J:I->bool`;
                 `rh_shares_part (J:I->bool) a`]
    RH_DIGIT_SUM_EXACT_SEQUENCE_HOM_SUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MUL; RH_DIGIT_SUM_EXACT_SEQUENCE_ABEL; GROUP_SUM]);;

let RH_DIGIT_SUM_EXACT_SEQUENCE_DECODE = prove
 (`!(ga:idx group) (gb:idx group) (gc:idx group) (f:idx->idx) (g:idx->idx)
    lf pa pb qa qb.
        group_homomorphism (ga,gb) f /\ group_homomorphism (gb,gc) g /\
        (!a a'. a IN group_carrier ga /\ a' IN group_carrier ga /\ f a = f a'
                ==> a = a') /\
        (!b. b IN group_carrier gb
             ==> (g b = group_id gc <=>
                  ?a. a IN group_carrier ga /\ f a = b)) /\
        (!c. c IN group_carrier gc
             ==> lf c IN group_carrier gb /\ g (lf c) = c) /\
        pa IN group_carrier gc /\ pb IN group_carrier gc /\
        qa IN group_carrier ga /\ qb IN group_carrier ga /\
        group_mul gb (lf pa) (f qa) = group_mul gb (lf pb) (f qb)
        ==> pa = pb /\ qa = qb`,
  ASM_SMT_TAC[RH_DIGIT_SUM_EXACT_SEQUENCE_HOM_IN; GROUP_HOMOMORPHISM_MUL;
    GROUP_MUL_RID; GROUP_MUL_LCANCEL]);;

let RH_DIGIT_SUM_EXACT_SEQUENCE_IN_IXPROD = prove
 (`!X Y a. a IN ixprod X Y ==> ixfst a IN X /\ ixsnd a IN Y`,
  MATCH_ACCEPT_TAC RH_LABEL_READ_EQUIV_IXPROD_IN);;

let RH_DIGIT_SUM_EXACT_SEQUENCE_ZIP_LE = prove
 (`!(ga:idx group) (gb:idx group) (gc:idx group) (f:idx->idx) (g:idx->idx)
    lf (u:idx->idx) (J:I->bool) (s:I->real^2->bool) (V:(real^2)view)
    (W:(real^2)view) (x:idx->idx) (y:idx->idx).
        group_homomorphism (ga,gb) f /\ group_homomorphism (gb,gc) g /\
        (!a a'. a IN group_carrier ga /\ a' IN group_carrier ga /\ f a = f a'
                ==> a = a') /\
        (!b. b IN group_carrier gb
             ==> (g b = group_id gc <=>
                  ?a. a IN group_carrier ga /\ f a = b)) /\
        (!c. c IN group_carrier gc
             ==> lf c IN group_carrier gb /\ g (lf c) = c) /\
        FINITE J /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_view_le
              (rh_view_read J ga
                 (rh_view_prod (rh_view_read J gc V (\e. g (x e)) s) W)
                 (\ab. group_mul ga (u (ixfst ab)) (y (ixsnd ab))) s)
              (rh_view_comap
                 (rh_shares J ga
                    (ixprod (rh_shares J gc (rh_view_carrier V)
                                       (\e. g (x e)))
                            (rh_view_carrier W))
                    (\ab. group_mul ga (u (ixfst ab)) (y (ixsnd ab))))
                 (rh_view_read J gb (rh_view_prod V W)
                    (\ab. group_mul gb (x (ixfst ab)) (f (y (ixsnd ab)))) s)
                 (\a. ixpair (ixpair (rh_shares_base (ixfst (rh_shares_base a)))
                                     (ixsnd (rh_shares_base a)))
                             (ixfun J (\i. group_mul gb
                                     (lf (rh_shares_part J
                                            (ixfst (rh_shares_base a)) i))
                                     (f (rh_shares_part J a i))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_view_le; RH_VIEW_REL_COMAP] THEN
  MAP_EVERY X_GEN_TAC [`t:real^2`; `a:idx`; `b:idx`] THEN
  SIMP_TAC[RH_VIEW_REL_READ; RH_VIEW_REL_PROD; ASSUME `FINITE (J:I->bool)`;
           ASSUME `!i. i IN J ==> FINITE ((s:I->real^2->bool) i)`] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th -> if concl th = `FINITE (J:I->bool)` then th else
    SIMP_RULE[ASSUME `FINITE (J:I->bool)`;
     RH_READ_FINITE_BASE_PAIR; RH_READ_FRESH_PART_PAIR;
     TR_BASIC_IXPAIR] th) THEN
  SUBGOAL_THEN
   `!z. z IN rh_shares (J:I->bool) ga
              (ixprod (rh_shares J gc (rh_view_carrier (V:(real^2)view))
                         (\e. (g:idx->idx) ((x:idx->idx) e)))
                      (rh_view_carrier (W:(real^2)view)))
              (\ab. group_mul ga ((u:idx->idx) (ixfst ab))
                                 ((y:idx->idx) (ixsnd ab)))
        ==> rh_shares_base z IN
              ixprod (rh_shares J gc (rh_view_carrier V) (\e. g (x e)))
                     (rh_view_carrier W) /\
            ixfst (rh_shares_base z) IN
              rh_shares J gc (rh_view_carrier V) (\e. g (x e)) /\
            ixsnd (rh_shares_base z) IN rh_view_carrier W /\
            (!i. i IN J ==> rh_shares_part J z i IN group_carrier ga) /\
            (!i. i IN J ==> rh_shares_part J (ixfst (rh_shares_base z)) i
                              IN group_carrier gc)`
  (LABEL_TAC "sh") THENL
   [ASM_SMT_TAC[RH_SHARES_IN; RH_DIGIT_SUM_EXACT_SEQUENCE_IN_IXPROD];
    ALL_TAC] THEN
  REMOVE_THEN "sh" (fun th ->
    MAP_EVERY (fun t -> MP_TAC(SPEC t th)) [`a:idx`; `b:idx`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i IN (J:I->bool) /\
        group_mul gb ((lf:idx->idx) (rh_shares_part J (ixfst (rh_shares_base a)) i))
                     ((f:idx->idx) (rh_shares_part J a i)) =
        group_mul gb (lf (rh_shares_part J (ixfst (rh_shares_base b)) i))
                     (f (rh_shares_part J b i))
        ==> rh_shares_part J (ixfst (rh_shares_base a)) i =
            rh_shares_part J (ixfst (rh_shares_base b)) i /\
            rh_shares_part J a i = rh_shares_part J b i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_SUM_EXACT_SEQUENCE_DECODE];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_DIGIT_SUM_EXACT_SEQUENCE_CARD_NZ = prove
 (`!(G:idx group). FINITE (group_carrier G) ==> ~(&(CARD (group_carrier G)) = &0)`,
  SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0] THEN MESON_TAC[GROUP_ID; NOT_IN_EMPTY]);;

let RH_DIGIT_SUM_EXACT_SEQUENCE_BASELINE_ADD = prove
 (`!(k:A ring) P (ga:idx group) (gb:idx group) (gc:idx group)
    (f:idx->idx) (g:idx->idx) (J:I->bool) (s:I->real^2->bool).
        rh_cold_price k P /\
        abelian_group ga /\ FINITE (group_carrier ga) /\
        abelian_group gb /\ FINITE (group_carrier gb) /\
        abelian_group gc /\ FINITE (group_carrier gc) /\
        group_homomorphism (ga,gb) f /\ group_homomorphism (gb,gc) g /\
        (!a a'. a IN group_carrier ga /\ a' IN group_carrier ga /\ f a = f a'
                ==> a = a') /\
        IMAGE g (group_carrier gb) = group_carrier gc /\
        (!b. b IN group_carrier gb
             ==> (g b = group_id gc <=>
                  ?a. a IN group_carrier ga /\ f a = b)) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i))
        ==> rh_price_baseline k P J gb s =
            rh_price_baseline k P J ga s + rh_price_baseline k P J gc s`,
  ASM_SMT_TAC[RH_COLD_PRICE_BASELINE_EQ; RH_DIGIT_SUM_EXACT_SEQUENCE_CARD; REAL_OF_NUM_MUL;
    LIB_RLOG_MUL; RH_DIGIT_SUM_EXACT_SEQUENCE_CARD_NZ]);;

let RH_DIGIT_SUM_EXISTS_CARRY_READ_COST_LE = prove
 (`!(k:A ring) P (ga:idx group) (gb:idx group) (gc:idx group)
    (f:idx->idx) (g:idx->idx) (V:(real^2)view) (W:(real^2)view)
    (x:idx->idx) (y:idx->idx) (J:I->bool) (s:I->real^2->bool).
        rh_cold_price k P /\
        abelian_group ga /\ FINITE (group_carrier ga) /\
        abelian_group gb /\ FINITE (group_carrier gb) /\
        abelian_group gc /\ FINITE (group_carrier gc) /\
        group_homomorphism (ga,gb) f /\ group_homomorphism (gb,gc) g /\
        (!a a'. a IN group_carrier ga /\ a' IN group_carrier ga /\ f a = f a'
                ==> a = a') /\
        IMAGE g (group_carrier gb) = group_carrier gc /\
        (!b. b IN group_carrier gb
             ==> (g b = group_id gc <=>
                  ?a. a IN group_carrier ga /\ f a = b)) /\
        FINITE J /\ ~(J = {}) /\ (!i. i IN J ==> FINITE (s i)) /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        FINITE (rh_view_carrier W) /\ ~(rh_view_carrier W = {}) /\
        (!e. e IN rh_view_carrier V ==> x e IN group_carrier gb) /\
        (!e. e IN rh_view_carrier W ==> y e IN group_carrier ga)
        ==> ?u. (!z. z IN rh_shares J gc (rh_view_carrier V) (\e. g (x e))
                     ==> u z IN group_carrier ga) /\
                rh_cold_price_read_cost k P gc V (\e. g (x e))
                  (rh_profile_mask J s) +
                rh_cold_price_read_cost k P ga
                  (rh_view_prod (rh_view_read J gc V (\e. g (x e)) s) W)
                  (\ab. group_mul ga (u (ixfst ab)) (y (ixsnd ab)))
                  (rh_profile_mask J s) <=
                rh_cold_price_read_cost k P gb (rh_view_prod V W)
                  (\ab. group_mul gb (x (ixfst ab)) (f (y (ixsnd ab))))
                  (rh_profile_mask J s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!a a'. a IN group_carrier ga /\ a' IN group_carrier ga /\
           (f:idx->idx) a = f a' ==> a = a'` (fun finj ->
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_EXACT_SEQUENCE_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `lf:idx->idx`) THEN
  SUBGOAL_THEN
   `?u. !z. z IN rh_shares (J:I->bool) gc (rh_view_carrier (V:(real^2)view))
                 (\e. (g:idx->idx) ((x:idx->idx) e))
            ==> u z IN group_carrier (ga:idx group) /\
                (f:idx->idx) (u z) =
                group_div gb (x (rh_shares_base z))
                  (group_sum gb J (\i. (lf:idx->idx) (rh_shares_part J z i)))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_DIGIT_SUM_EXACT_SEQUENCE_CARRY THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:idx->idx` THEN DISCH_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!e. e IN rh_view_carrier (V:(real^2)view)
         ==> (g:idx->idx) ((x:idx->idx) e) IN group_carrier gc /\
             group_mul gb (x e) (group_id gb) = x e) /\
    (!b. b IN group_carrier (ga:idx group) ==> (f:idx->idx) b IN group_carrier gb)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RH_DIGIT_SUM_EXACT_SEQUENCE_HOM_IN; GROUP_MUL_RID];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o last o CONJUNCTS o MATCH_MP RH_COLD_PRICE_PRICE) THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_READ_COST_MASK; RH_VIEW_REL_PROD; RH_VIEW_REL_READ;
               TR_BASIC_FINITE_IXPROD; RH_SHARES_FINITE; TR_BASIC_IXPROD_EQ_EMPTY;
               RH_SHARES_NONEMPTY; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
               GROUP_MUL] THEN
  SUBGOAL_THEN `!e. e IN rh_view_carrier (W:(real^2)view)
                    ==> (f:idx->idx) ((y:idx->idx) e) IN group_carrier gb`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_COLD_PRICE_READ_COST_MASK; RH_VIEW_REL_PROD; TR_BASIC_FINITE_IXPROD;
    TR_BASIC_IXPROD_EQ_EMPTY; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; GROUP_MUL;
    rh_price_mask_cost; RH_PRICE_CENTER_PROD; RH_VIEW_READ_FINITE;
    RH_VIEW_READ_NONEMPTY] THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_EXACT_SEQUENCE_BASELINE_ADD) THEN
  ASM_REWRITE_TAC[finj] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= y ==> a - b - c + x - (a + w) - d <= y - (b + w) - (d + c)`) THEN
  ABBREV_TAC
   `zp = \a. ixpair (ixpair (rh_shares_base (ixfst (rh_shares_base a)))
                             (ixsnd (rh_shares_base a)))
                     (ixfun (J:I->bool) (\i. group_mul gb
                        ((lf:idx->idx) (rh_shares_part J
                              (ixfst (rh_shares_base a)) i))
                        ((f:idx->idx) (rh_shares_part J a i))))` THEN
  ABBREV_TAC
   `SA = rh_shares (J:I->bool) ga
           (ixprod (rh_shares J gc (rh_view_carrier (V:(real^2)view))
                      (\e. (g:idx->idx) ((x:idx->idx) e)))
                   (rh_view_carrier (W:(real^2)view)))
           (\ab. group_mul ga ((u:idx->idx) (ixfst ab)) ((y:idx->idx) (ixsnd ab)))` THEN
  SUBGOAL_THEN `!a. a IN SA ==> (zp:idx->idx) a IN
                  rh_shares (J:I->bool) gb
                    (ixprod (rh_view_carrier (V:(real^2)view))
                            (rh_view_carrier (W:(real^2)view)))
                    (\ab. group_mul gb ((x:idx->idx) (ixfst ab))
                                       ((f:idx->idx) ((y:idx->idx) (ixsnd ab))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:idx` THEN DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["zp"] THEN
    MATCH_MP_TAC RH_DIGIT_SUM_EXACT_SEQUENCE_ZIP_IN THEN
    MAP_EVERY EXISTS_TAC [`ga:idx group`; `gc:idx group`; `g:idx->idx`;
                          `u:idx->idx`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "SA" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (SA:idx->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "SA" THEN
    ASM_SIMP_TAC[RH_SHARES_FINITE; TR_BASIC_FINITE_IXPROD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_view_le
      (rh_view_read (J:I->bool) ga
         (rh_view_prod (rh_view_read J gc (V:(real^2)view)
                          (\e. (g:idx->idx) ((x:idx->idx) e)) s)
                       (W:(real^2)view))
         (\ab. group_mul ga ((u:idx->idx) (ixfst ab)) ((y:idx->idx) (ixsnd ab))) s)
      (rh_view_comap SA
         (rh_view_read J gb (rh_view_prod V W)
            (\ab. group_mul gb (x (ixfst ab)) ((f:idx->idx) (y (ixsnd ab)))) s)
         zp)`
  (LABEL_TAC "le") THENL
   [MAP_EVERY EXPAND_TAC ["SA"; "zp"] THEN
    MATCH_MP_TAC RH_DIGIT_SUM_EXACT_SEQUENCE_ZIP_LE THEN
    ASM_REWRITE_TAC[finj];
    ALL_TAC]) THEN
  USE_THEN "le" (MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`]
   (ISPECL [`k:A ring`; `rh_triv_av (k:A ring)`;
            `P:plane_price`] RH_PRICE_CENTER_MONO))) THEN
  MATCH_MP_TAC(MESON[REAL_LE_TRANS]
   `p /\ b <= c ==> (p ==> a <= b) ==> a <= c`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_VIEW_REL_COMAP; RH_VIEW_REL_READ; RH_VIEW_REL_PROD; EXTENSION;
      IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[RH_PRICE_CENTER_COMAP_LE; RH_VIEW_REL_READ; RH_VIEW_REL_PROD;
      TR_BASIC_FINITE_IXPROD; RH_SHARES_FINITE]]);;
