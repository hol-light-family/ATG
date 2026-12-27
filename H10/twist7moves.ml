(* ========================================================================= *)
(* The cancellation in the genus sum for D = 7 (mod 8): the involution of    *)
(* M. Bhargava and A. Burungale, "A Diophantine definition of Z in Q",       *)
(* proof of Theorem 2.3, for the sum of the genus criterion of Y. Tian,      *)
(* X. Yuan and S. Zhang, "Genus periods, genus points and congruent number   *)
(* problem", Asian J. Math. 21 (2017), that belongs to D = 7 (mod 8).        *)
(*                                                                           *)
(* For a squarefree odd D the sum tyz7_genus_sum of Elliptic/tyzgenus7.ml,   *)
(* taken for the function "1 if redei_odd, else 0", counts modulo 2 the      *)
(* factorizations D = d0 d1 ... dr into factors greater than 1, with         *)
(* d0 = 7 and d1, ..., dr = 1 modulo 8 and d1, ..., dr unordered, all of     *)
(* whose factors are redei_odd (TYZ7_REDEI_SUM_ODD). The theorem of this     *)
(* file is                                                                   *)
(*                                                                           *)
(*   TYZ7_REDEI_SUM_CANCEL                                                   *)
(*                                                                           *)
(* Let E be a finite set of primes of D, and for q in E let cen q be a       *)
(* prime of D and l q a prime of D with l q = 1 (mod 8), such that the       *)
(* primes of D other than l q at which l q is a non-residue are exactly q    *)
(* and cen q (bbg_link of H10/twistgenus.ml), and such that no l q is one    *)
(* of the primes q' or cen q', q' in E. Then the sum has the parity of the   *)
(* number of those of these factorizations in which, for every q in E, the   *)
(* primes q and cen q divide the same factor.                                *)
(*                                                                           *)
(* The proof is the involution of Bhargava and Burungale:                    *)
(*                                                                           *)
(* - in a factorization with all factors redei_odd the prime l q lies in     *)
(*   one factor with a prime at which it is a non-residue                    *)
(*   (REDEI_ODD_NEIGHBOUR), that is with q or with cen q;                    *)
(*                                                                           *)
(* - if q and cen q lie in different factors, then l q lies with exactly     *)
(*   one of them, and moving it to the factor of the other gives a           *)
(*   factorization of the same kind: both factors stay redei_odd             *)
(*   (REDEI_ODD_PENDANT, twice), their residues modulo 8 do not change       *)
(*   since l q = 1 (mod 8), the factor that loses l q keeps a prime, and     *)
(*   the product is the same. The move is an involution without fixed        *)
(*   points, and it does not change which of the primes other than l q lie   *)
(*   together. So, one q after the other, the factorizations in which some   *)
(*   q is separated from cen q cancel modulo 2.                              *)
(*                                                                           *)
(* The summands are pairs (d0,s); the swap bbg_sw of a prime between two     *)
(* factors, the relation bbg_link and the two counting lemmas are taken from *)
(* H10/twistgenus.ml.                                                        *)
(* ========================================================================= *)

needs "Elliptic/tyzgenus.ml";;
needs "Elliptic/tyzgenus7.ml";;
needs "H10/twistgenus.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The summands of the genus sum as pairs (d0,s): bbm_fact D t says that t   *)
(* is in the index set of tyz7_genus_sum for D, bbm_summand D t that         *)
(* moreover all factors are redei_odd. bbm_factors t is the set of the       *)
(* factors, and bbm_conn t p p' says that p and p' divide the same factor.   *)
(* ------------------------------------------------------------------------- *)

let bbm_fact = new_definition
 `bbm_fact (D:num) (d0:num,s:num->bool) <=>
        (d0 == 7) (mod 8) /\ FINITE s /\
        (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
        d0 * nproduct s (\d. d) = D`;;

let bbm_summand = new_definition
 `bbm_summand (D:num) (d0:num,s:num->bool) <=>
        bbm_fact D (d0,s) /\ redei_odd d0 /\ (!d. d IN s ==> redei_odd d)`;;

let bbm_factors = new_definition
 `bbm_factors (d0:num,s:num->bool) = d0 INSERT s`;;

let bbm_conn = new_definition
 `bbm_conn (t:num#(num->bool)) (p:num) (p':num) <=>
        ?x. x IN bbm_factors t /\ p divides x /\ p' divides x`;;

(* ------------------------------------------------------------------------- *)
(* For squarefree D the factors of a summand are greater than 1, squarefree  *)
(* and pairwise coprime, and their product is D. So each prime of D divides  *)
(* exactly one of them.                                                      *)
(* ------------------------------------------------------------------------- *)

let BBM_FACTORS = prove
 (`!D d0 s.
        squarefree D /\ bbm_fact D (d0,s)
        ==> FINITE s /\ ~(d0 IN s) /\
            (!x. x IN bbm_factors (d0,s)
                 ==> 1 < x /\ x divides D /\ squarefree x) /\
            (!x y. x IN bbm_factors (d0,s) /\
                   y IN bbm_factors (d0,s) /\ ~(x = y)
                   ==> coprime(x,y)) /\
            nproduct (bbm_factors (d0,s)) (\x. x) = D`,
  ASM_SMT_TAC[bbm_fact; bbm_factors; TYZ7_GENUS_FACTORS]);;

let BBM_FACTORS_T = prove
 (`!D t. squarefree D /\ bbm_fact D t
         ==> FINITE(bbm_factors t) /\
             (!x. x IN bbm_factors t
                  ==> 1 < x /\ x divides D /\ squarefree x) /\
             (!x y. x IN bbm_factors t /\ y IN bbm_factors t /\ ~(x = y)
                    ==> coprime(x,y)) /\
             nproduct (bbm_factors t) (\x. x) = D`,
  ASM_SMT_TAC[FORALL_PAIR_THM; BBM_FACTORS; bbm_factors; FINITE_INSERT]);;

let BBM_SUMMAND = prove
 (`!D t. bbm_summand D t <=>
         bbm_fact D t /\ !x. x IN bbm_factors t ==> redei_odd x`,
  REWRITE_TAC[FORALL_PAIR_THM; bbm_summand; bbm_factors; FORALL_IN_INSERT]);;

let BBM_FACTOR_EXISTS = prove
 (`!D t p. squarefree D /\ bbm_fact D t /\ prime p /\ p divides D
           ==> ?x. x IN bbm_factors t /\ p divides x`,
  ASM_SMT_TAC[BBG_PRIME_DIVIDES_NPRODUCT; BBM_FACTORS_T]);;

let BBM_FACTOR_UNIQUE = prove
 (`!D t p x y.
        squarefree D /\ bbm_fact D t /\ prime p /\
        x IN bbm_factors t /\ y IN bbm_factors t /\
        p divides x /\ p divides y
        ==> x = y`,
  ASM_SMT_TAC[BBM_FACTORS_T; COPRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* In a summand a prime l = 1 (mod 8) of D lies in one factor with a prime   *)
(* at which it is a non-residue, since that factor is redei_odd              *)
(* (REDEI_ODD_NEIGHBOUR).                                                    *)
(* ------------------------------------------------------------------------- *)

let BBM_LINKED = prove
 (`!D t l. squarefree D /\ ODD D /\ bbm_summand D t /\
           prime l /\ (l == 1) (mod 8) /\ l divides D
           ==> ?r. prime r /\ r divides D /\ ~(r = l) /\
                   legbit r (&l) /\ bbm_conn t l r`,
  ASM_SMT_TAC[BBM_SUMMAND; BBM_FACTORS_T; BBM_FACTOR_EXISTS;
    REDEI_ODD_NEIGHBOUR; BBG_ODD_DIVISOR; bbm_conn;
    DIVIDES_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Moving a prime. bbg_sw l e takes l out of the factor that it divides and  *)
(* puts it into the factor divisible by e; bbm_map applies a function to     *)
(* all factors of a pair. bbm_move l q z, for a prime l between the primes   *)
(* q and z, moves l to z if it lies with q and to q otherwise.               *)
(* ------------------------------------------------------------------------- *)

let bbm_map = new_definition
 `bbm_map (f:num->num) (d0:num,s:num->bool) = (f d0,IMAGE f s)`;;

let bbm_move = new_definition
 `bbm_move (l:num) (q:num) (z:num) (d0:num,s:num->bool) =
        (bbg_sw l (if bbm_conn (d0,s) l q then z else q) d0,
         IMAGE (bbg_sw l (if bbm_conn (d0,s) l q then z else q)) s)`;;

let BBM_MOVE_MAP = prove
 (`!l q z t. bbm_move l q z t =
             bbm_map (bbg_sw l (if bbm_conn t l q then z else q)) t`,
  REWRITE_TAC[FORALL_PAIR_THM; bbm_move; bbm_map]);;

let BBM_FACTORS_MAP = prove
 (`!f t. bbm_factors (bbm_map f t) = IMAGE f (bbm_factors t)`,
  REWRITE_TAC[FORALL_PAIR_THM; bbm_map; bbm_factors; IMAGE_CLAUSES]);;

let BBM_MAP_MAP = prove
 (`!f g t. (!x. x IN bbm_factors t ==> g(f x) = x)
           ==> bbm_map g (bbm_map f t) = t`,
  REWRITE_TAC[FORALL_PAIR_THM; bbm_map; bbm_factors; FORALL_IN_INSERT;
              PAIR_EQ] THEN
  ASM_SMT_TAC[IN_IMAGE]);;

let BBM_FACT_MAP = prove
 (`!D f t.
        squarefree D /\ bbm_fact D t /\
        (!x y. x IN bbm_factors t /\ y IN bbm_factors t /\ f x = f y
               ==> x = y) /\
        (!x. x IN bbm_factors t ==> 1 < f x /\ (f x == x) (mod 8)) /\
        nproduct (bbm_factors t) f = D
        ==> bbm_fact D (bbm_map f t)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`D:num`; `f:num->num`; `d0:num`; `s:num->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL BBM_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(d0:num) IN bbm_factors (d0,s) /\
    (!x. x IN s ==> x IN bbm_factors (d0,s))`
  STRIP_ASSUME_TAC THENL [SIMP_TAC[bbm_factors; IN_INSERT]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [bbm_fact]) THEN
  REWRITE_TAC[bbm_map; bbm_fact] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[CONG_TRANS];
    ASM_SIMP_TAC[FINITE_IMAGE];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_MESON_TAC[CONG_TRANS];
    ASM_SMT_TAC[NPRODUCT_IMAGE; o_DEF; ETA_AX; bbm_factors;
      NPRODUCT_CLAUSES]]);;

let BBM_CONN_MAP_SW = prove
 (`!l e t p p'.
        prime l /\ prime p /\ prime p' /\ ~(p = l) /\ ~(p' = l)
        ==> (bbm_conn (bbm_map (bbg_sw l e) t) p p' <=> bbm_conn t p p')`,
  ASM_SIMP_TAC[bbm_conn; BBM_FACTORS_MAP; EXISTS_IN_IMAGE; BBG_SW_DIVIDES]);;

(* ------------------------------------------------------------------------- *)
(* The move in one direction. The prime l lies in the factor h with e1, and  *)
(* e2 lies in another factor h'; among the primes of D other than l, the     *)
(* non-residues of l are exactly e1 and e2. Then l can be moved from h to    *)
(* h': both factors stay redei_odd by REDEI_ODD_PENDANT, the residues        *)
(* modulo 8 do not change since l = 1 (mod 8), and moving l back to the      *)
(* factor of e1 restores the summand.                                        *)
(* ------------------------------------------------------------------------- *)

let BBM_SHIFT = prove
 (`!D t l e1 e2 h h'.
        squarefree D /\ ODD D /\ bbm_summand D t /\
        prime l /\ (l == 1) (mod 8) /\ prime e1 /\ prime e2 /\
        ~(e1 = l) /\ ~(e2 = l) /\
        (!r. prime r /\ r divides D /\ ~(r = l)
             ==> (legbit r (&l) <=> r = e1 \/ r = e2)) /\
        h IN bbm_factors t /\ h' IN bbm_factors t /\ ~(h = h') /\
        l divides h /\ e1 divides h /\ e2 divides h'
        ==> bbm_summand D (bbm_map (bbg_sw l e2) t) /\
            (!x. x IN bbm_factors t ==> bbg_sw l e1 (bbg_sw l e2 x) = x) /\
            bbm_conn (bbm_map (bbg_sw l e2) t) l e2 /\
            ~bbm_conn (bbm_map (bbg_sw l e2) t) l e1`,
  REWRITE_TAC[BBM_SUMMAND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BBM_FACTORS_T) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN bbm_factors t ==> (l divides x <=> x = h)) /\
    (!x. x IN bbm_factors t ==> (e1 divides x <=> x = h)) /\
    (!x. x IN bbm_factors t ==> (e2 divides x <=> x = h'))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BBM_FACTOR_UNIQUE];
    ALL_TAC] THEN
  UNDISCH_TAC `l divides h` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `1 < l * h0 /\ (l * h0) divides D /\ squarefree(l * h0) /\
    1 < h' /\ h' divides D /\ squarefree h'`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SQUAREFREE_MUL]) THEN
  SUBGOAL_THEN
   `~(l = 0) /\ ~(l divides h0) /\ ~(l divides h') /\
    ~(e1 divides h') /\ ~(e2 divides l * h0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN ASM_MESON_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `e1 divides h0 /\ h0 divides D /\ ~(e2 divides h0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME];
      UNDISCH_TAC `(l * h0) divides D` THEN CONV_TAC NUMBER_RULE;
      UNDISCH_TAC `~(e2 divides l * h0)` THEN
      REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ODD h0 /\ ODD h'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_SIMP_TAC[BBG_ODD_DIVISOR];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < h0 /\ 1 < l * h'` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_ONE; PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h0 == l * h0) (mod 8) /\ (l * h' == h') (mod 8)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[BBG_CONG_LMUL1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN bbm_factors t
        ==> bbg_sw l e2 x =
            if x = l * h0 then h0 else if x = h' then l * h' else x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[bbg_sw; DIV_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN bbm_factors t ==> bbg_sw l e1 (bbg_sw l e2 x) = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[bbg_sw];
      COND_CASES_TAC THENL
       [ASM_SIMP_TAC[bbg_sw; DIV_MULT;
                     NUMBER_RULE `(l:num) divides l * h`];
        ASM_SIMP_TAC[bbg_sw]]];
    ALL_TAC] THEN
  REWRITE_TAC[BBM_FACTORS_MAP; FORALL_IN_IMAGE; bbm_conn; EXISTS_IN_IMAGE;
              NOT_EXISTS_THM;
              TAUT `~(a /\ b /\ c) <=> a ==> ~(b /\ c)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BBM_FACT_MAP THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[CONG_REFL];
      MP_TAC(ISPECL [`bbg_sw l e2`; `bbm_factors t`; `l * h0:num`]
        NPRODUCT_DELETE) THEN
      MP_TAC(ISPECL
       [`bbg_sw l e2`; `bbm_factors t DELETE (l * h0)`; `h':num`]
        NPRODUCT_DELETE) THEN
      MP_TAC(ISPECL [`\x:num. x`; `bbm_factors t`; `l * h0:num`]
        NPRODUCT_DELETE) THEN
      MP_TAC(ISPECL
       [`\x:num. x`; `bbm_factors t DELETE (l * h0)`; `h':num`]
        NPRODUCT_DELETE) THEN
      ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
      REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
      SUBGOAL_THEN
       `nproduct (bbm_factors t DELETE (l * h0) DELETE h') (bbg_sw l e2) =
        nproduct (bbm_factors t DELETE (l * h0) DELETE h') (\x. x)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[NPRODUCT_EQ];
        ASM_SIMP_TAC[MULT_AC]]];
    ASM_SMT_TAC[REDEI_ODD_PENDANT; DIVIDES_TRANS];
    FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `h':num` THEN
    ASM_SIMP_TAC[NUMBER_RULE `(l:num) divides l * h`; DIVIDES_LMUL];
    ASM_SMT_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME]]);;

(* ------------------------------------------------------------------------- *)
(* The move. Let bbg_link D l q z hold: among the primes of D other than l,  *)
(* the non-residues of the prime l = 1 (mod 8) are exactly q and z. If q     *)
(* and z lie in different factors of a summand, then l lies with exactly     *)
(* one of them, and bbm_move l q z takes it to the other. This gives a       *)
(* summand again, does not change which primes other than l lie together,    *)
(* is its own inverse and has no fixed point.                                *)
(* ------------------------------------------------------------------------- *)

let BBM_MOVE = prove
 (`!D l q z t.
        squarefree D /\ ODD D /\ bbg_link D l q z /\
        bbm_summand D t /\ ~bbm_conn t q z
        ==> bbm_summand D (bbm_move l q z t) /\
            (!p p'. prime p /\ prime p' /\ ~(p = l) /\ ~(p' = l)
                    ==> (bbm_conn (bbm_move l q z t) p p' <=>
                         bbm_conn t p p')) /\
            bbm_move l q z (bbm_move l q z t) = t /\
            ~(bbm_move l q z t = t)`,
  REWRITE_TAC[bbg_link] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `bbm_fact D t` ASSUME_TAC THENL
   [ASM_MESON_TAC[BBM_SUMMAND]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BBM_LINKED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `bbm_conn t l q \/ bbm_conn t l z` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `bbm_conn t l q` THENL
   [ASM_SMT_TAC[bbm_conn; BBM_FACTOR_EXISTS; BBM_SHIFT; BBM_MOVE_MAP;
      BBM_CONN_MAP_SW; BBM_MAP_MAP];
    SUBGOAL_THEN `bbm_conn t l z` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?h. h IN bbm_factors t /\ l divides h /\ z divides h`
     (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC)
    THENL [ASM_REWRITE_TAC[GSYM bbm_conn]; ALL_TAC] THEN
    MP_TAC(SPECL [`D:num`; `t:num#(num->bool)`; `q:num`]
      BBM_FACTOR_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h':num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(h:num = h')` ASSUME_TAC THENL
     [ASM_SMT_TAC[bbm_conn];
      ALL_TAC] THEN
    ASM_SMT_TAC[BBM_SHIFT; BBM_MOVE_MAP; BBM_CONN_MAP_SW; BBM_MAP_MAP]]);;

(* ------------------------------------------------------------------------- *)
(* The cancellation. For a finite set E of primes q with centres cen q and   *)
(* linking primes l q, the summands in which a given q is separated from     *)
(* cen q, while the primes of E treated before are not separated from        *)
(* their centres, are permuted by the move of l q without fixed points. By   *)
(* induction on E the number of summands has the parity of the number of     *)
(* those in which every q in E lies with cen q.                              *)
(* ------------------------------------------------------------------------- *)

let BBM_FINITE_SUMMANDS = prove
 (`!D. squarefree D ==> FINITE {t | bbm_summand D t}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{(d0,s) | (d0 == 7) (mod 8) /\ FINITE s /\
              (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
              d0 * nproduct s (\d. d) = D}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TYZ7_GENUS_INDEX_FINITE THEN ASM_MESON_TAC[SQUAREFREE_0];
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ;
                bbm_summand; bbm_fact] THEN
    ASM_SMT_TAC[]]);;

let BBM_PARITY = prove
 (`!D (cen:num->num) (l:num->num) E.
        squarefree D /\ ODD D /\ FINITE E /\
        (!q. q IN E ==> bbg_link D (l q) q (cen q)) /\
        (!q q'. q IN E /\ q' IN E ==> ~(q' = l q) /\ ~(cen q' = l q))
        ==> (ODD(CARD {t | bbm_summand D t}) <=>
             ODD(CARD {t | bbm_summand D t /\
                           !q. q IN E ==> bbm_conn t q (cen q)}))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT
   `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c ==> d ==> e`] THEN
  STRIP_TAC THEN SPEC_TAC(`E:num->bool`,`E:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `E:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_INSERT]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  MP_TAC(ISPECL
   [`\t:num#(num->bool). bbm_conn t q ((cen:num->num) q)`;
    `{t | bbm_summand D t /\
          !q. q IN E ==> bbm_conn t q ((cen:num->num) q)}`]
   BBG_ODD_CARD_SPLIT) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{t | bbm_summand D t}` THEN
      ASM_SMT_TAC[BBM_FINITE_SUMMANDS];
      ALL_TAC] THEN
    MATCH_MP_TAC BBG_INVOLUTION_EVEN THEN
    EXISTS_TAC `bbm_move ((l:num->num) q) q ((cen:num->num) q)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{t | bbm_summand D t}` THEN
      ASM_SMT_TAC[BBM_FINITE_SUMMANDS];
      ALL_TAC] THEN
    ASM_SMT_TAC[BBM_MOVE; bbg_link];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The genus sum. Its parity is that of the number of summands               *)
(* (TYZ7_REDEI_SUM_ODD), and the summands in which some q in E is            *)
(* separated from cen q cancel.                                              *)
(* ------------------------------------------------------------------------- *)

let BBM_SUMMAND_SET = prove
 (`!D. {(d0,s) |
        (d0 == 7) (mod 8) /\ FINITE s /\
        (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
        d0 * nproduct s (\d. d) = D /\
        redei_odd d0 /\ (!d. d IN s ==> redei_odd d)} =
       {t | bbm_summand D t}`,
  GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ; bbm_summand;
              bbm_fact] THEN
  ASM_SMT_TAC[]);;

let BBM_CONN_SET = prove
 (`!D (cen:num->num) E.
        {(d0,s) |
         (d0 == 7) (mod 8) /\ FINITE s /\
         (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
         d0 * nproduct s (\d. d) = D /\
         redei_odd d0 /\ (!d. d IN s ==> redei_odd d) /\
         (!q. q IN E
              ==> ?x. x IN d0 INSERT s /\ q divides x /\ cen q divides x)} =
        {t | bbm_summand D t /\ !q. q IN E ==> bbm_conn t q (cen q)}`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ; bbm_summand;
              bbm_fact; bbm_conn; bbm_factors] THEN
  ASM_SMT_TAC[]);;

let TYZ7_REDEI_SUM_CANCEL = prove
 (`!D (cen:num->num) (l:num->num) E.
        squarefree D /\ ODD D /\ FINITE E /\
        (!q. q IN E ==> bbg_link D (l q) q (cen q)) /\
        (!q q'. q IN E /\ q' IN E ==> ~(q' = l q) /\ ~(cen q' = l q))
        ==> (ODD(tyz7_genus_sum (\d. if redei_odd d then 1 else 0) D) <=>
             ODD(CARD {(d0,s) |
                       (d0 == 7) (mod 8) /\ FINITE s /\
                       (!d. d IN s ==> 1 < d /\ (d == 1) (mod 8)) /\
                       d0 * nproduct s (\d. d) = D /\
                       redei_odd d0 /\ (!d. d IN s ==> redei_odd d) /\
                       (!q. q IN E
                            ==> ?x. x IN d0 INSERT s /\
                                    q divides x /\ cen q divides x)}))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(D = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TYZ7_REDEI_SUM_ODD; BBM_SUMMAND_SET; BBM_CONN_SET] THEN
  ASM_SMT_TAC[BBM_PARITY]);;
