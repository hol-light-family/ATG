(* ========================================================================= *)
(* Beal's conjecture, signature (3,5,5): the local obstructions at split     *)
(* primes q = 1 (mod 15).                                                    *)
(*                                                                           *)
(* The theorems, for beal_pair_fifth_conditions x y b d u                    *)
(* (Beal/beal_pair_fifth_base.ml): BEAL_PAIR_FIFTH_SPLIT00 (d = u = 0: the   *)
(* product of the ten primes below divides x y), _SPLIT01 (d = 0, u = 1:     *)
(* 61 divides b), _SPLIT10 (d = 1, u = 0: 8401 = 31 * 271 divides b),        *)
(* _SPLIT02 and _SPLIT12 (u = 2: the conditions do not hold). They follow    *)
(* from the five computations below with BEAL_PAIR_FIFTH_CONDITIONS_LOCAL    *)
(* and the coprimality of x and y.                                           *)
(*                                                                           *)
(* COMPUTATION. Each check is stated with the predicate                      *)
(* beal_pair_fifth_local d u q x y b of Beal/beal_pair_fifth_base.ml (the    *)
(* conditions modulo q; for a prime q = 1 mod 3 the existence of a with      *)
(* x + r y = c a^3 mod q is tested by the cubic character v^((q-1)/3),       *)
(* and the four powers of the listed root are all the roots of phi modulo    *)
(* q), and proved by inference:                                              *)
(*                                                                           *)
(*   theorem                      d u  q (root of phi)    conclusion         *)
(*   BEAL_PAIR_FIFTH_WHEEL_PASS   0 0  the ten q below    q divides x y      *)
(*   BEAL_PAIR_FIFTH_CHECK_01     0 1  61 (9)             61 divides b       *)
(*   BEAL_PAIR_FIFTH_CHECK_10     1 0  31 (2), 271 (10)   q divides b        *)
(*   BEAL_PAIR_FIFTH_CHECK_02     0 2  31 (2)             31 divides x and y *)
(*   BEAL_PAIR_FIFTH_CHECK_12     1 2  31 (2)             31 divides x and y *)
(*                                                                           *)
(* The wheel: q = 31, 61, 181, 211, 241, 421, 571, 691, 751, 1201 with the   *)
(* roots 2, 9, 42, 55, 87, 252, 106, 89, 80, 105 of phi (and 10 modulo 271); *)
(* the product of the ten primes is 2607646983940621856686351.               *)
(*                                                                           *)
(* The proof. For a prime q = 3 k + 1:                                       *)
(* - Scaling: the conditions are kept by (x,y,b) |-> (v^3 x, v^3 y, v b)     *)
(*   (BEAL_PAIR_FIFTH_SPLIT_SCALE), so only b = 0 and b = 1 modulo q are     *)
(*   examined (BEAL_PAIR_FIFTH_SPLIT_TOP_B, _TOP_XY, _TOP_Z).                *)
(* - For b = b0 the classes of y modulo q are enumerated:                    *)
(*   beal_pair_fifth_split_cls d u q b0 l n says that the class y = n is     *)
(*   excluded unless n is in the list l. A class is excluded by one of the   *)
(*   four roots r = root^j (BEAL_PAIR_FIFTH_SPLIT_DEADCLS): with             *)
(*   X = 25^d b0^3 + (r - 1) n and c = (r - 1)^d (1 + r)^u, the power X^k    *)
(*   is neither 0 nor c^k modulo q, while X = c a^3 gives X^k = 0 or c^k     *)
(*   (Fermat: BEAL_PAIR_FIFTH_SPLIT_FERMAT). The classes that remain are     *)
(*   y = 0 for b0 = 0 and, for d = u = 0 and b0 = 1, y = 0 and y = 1 (then   *)
(*   x = 0).                                                                 *)
(* - The powers t^k modulo q are obtained for all t along the powers of a    *)
(*   primitive root (BEAL_PAIR_FIFTH_SPLIT_CHAIN: one product modulo q for   *)
(*   each t); ordinary OCaml chooses the root r for each class               *)
(*   (beal_pfs_classes), HOL checks it.                                      *)
(* Sizes: 2 q classes for each prime and each of d + u = 0, u = 2, and q     *)
(* classes (b0 = 1 only) for d + u = 1: 8,720 classes for the wheel, 61 for  *)
(* BEAL_PAIR_FIFTH_CHECK_01, 302 for _CHECK_10, 62 each for _CHECK_02 and    *)
(* _CHECK_12. Operands below 2^11.                                           *)
(*                                                                           *)
(* Names: constant beal_pair_fifth_split_cls, theorems                       *)
(* BEAL_PAIR_FIFTH_SPLIT_..., OCaml values beal_pfs_....                     *)
(* Used in Beal/beal_pair_fifth.ml (BEAL_PAIR_FIFTH_LOWER).                  *)
(* Priority: num (integer variables are annotated).                          *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_pair_fifth_base.ml";;
needs "Beal/beal_pair_fifth_ring.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The classes of residues, and the lemmas of the enumeration.               *)
(* ------------------------------------------------------------------------- *)

let beal_pair_fifth_split_cls = new_definition
 `beal_pair_fifth_split_cls (d:num) (u:num) (q:num) (b0:num) (l:num list)
                            (n:num) <=>
        !(x:int) (y:int) (b:int).
            (b == &b0) (mod &q) /\ (y == &n) (mod &q) /\
            beal_pair_fifth_local d u q x y b
            ==> MEM n l`;;

let BEAL_PAIR_FIFTH_SPLIT_MOD_CONG = prove
 (`!x y p. x MOD p = y ==> (&x:int == &y) (mod &p)`,
  ASM_SMT_TAC[num_congruent; CONG; MOD_MOD_REFL]);;

let BEAL_PAIR_FIFTH_SPLIT_FERMAT = prove
 (`!p n h. prime p /\ n * h + 1 = p
           ==> !t:int. ((t pow n) pow h == &0) (mod &p) \/
                       ((t pow n) pow h == &1) (mod &p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:int`; `&p:int`] INT_CONG_NUM_EXISTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  SUBGOAL_THEN
   `(a EXP (n * h) == 0) (mod p) \/ (a EXP (n * h) == 1) (mod p)`
  MP_TAC THENL
   [ASM_SMT_TAC[FERMAT_LITTLE_PRIME; CONG_0_DIVIDES; DIVIDES_REXP;
     PRIME_COPRIME_EQ; COPRIME_SYM; PRIME_1];
    REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_POW; INT_POW_POW] THEN
    MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(x:int == y) (mod p) ==> (y == z) (mod p) ==> (x == z) (mod p)`) THEN
    MATCH_MP_TAC INT_CONG_POW THEN
    ONCE_REWRITE_TAC[INTEGER_RULE
     `(x:int == y) (mod p) <=> (y == x) (mod p)`] THEN
    ASM_REWRITE_TAC[]]);;

let BEAL_PAIR_FIFTH_SPLIT_ROOT = prove
 (`!q r. (1 + r + r EXP 2 + r EXP 3 + r EXP 4) MOD q = 0
         ==> (beal_pair_fifth_phi (&r) == &0) (mod &q)`,
  ASM_SMT_TAC[BEAL_PAIR_FIFTH_SPLIT_MOD_CONG; beal_pair_fifth_phi;
    INT_OF_NUM_POW]);;

let BEAL_PAIR_FIFTH_SPLIT_CHAIN = prove
 (`!q k g z1 a b za zb.
        (g EXP k) MOD q = z1 ==> (g * a) MOD q = b ==> (z1 * za) MOD q = zb
        ==> (a EXP k) MOD q = za ==> (b EXP k) MOD q = zb`,
  ASM_SMT_TAC[MOD_EXP_MOD; MOD_MULT_MOD2; MULT_EXP]);;

let BEAL_PAIR_FIFTH_SPLIT_EXC = prove
 (`!d u q b0 l n. MEM n l ==> beal_pair_fifth_split_cls d u q b0 l n`,
  SIMP_TAC[beal_pair_fifth_split_cls]);;

let BEAL_PAIR_FIFTH_SPLIT_BASE = prove
 (`!P:num->bool. !n. n < 0 ==> P n`,
  REWRITE_TAC[LT]);;

let BEAL_PAIR_FIFTH_SPLIT_STEP = prove
 (`!(P:num->bool) k k'.
        SUC k = k' ==> (!n. n < k ==> P n) ==> P k ==> (!n. n < k' ==> P n)`,
  ASM_SMT_TAC[]);;

let BEAL_PAIR_FIFTH_SPLIT_RESIDUE = prove
 (`!q (y:int). ~(q = 0) ==> ?n. n < q /\ (y == &n) (mod &q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`y:int`; `&q:int`] INT_DIVISION) THEN
  ASM_SMT_TAC[INT_OF_NUM_EXISTS; INT_REM_EQ;
    INT_REM_REM]);;

let BEAL_PAIR_FIFTH_SPLIT_COMB = prove
 (`!d u q b0 l.
        ~(q = 0)
        ==> (!n. n < q ==> beal_pair_fifth_split_cls d u q b0 l n)
        ==> !(x:int) (y:int) (b:int).
                (b == &b0) (mod &q) /\ beal_pair_fifth_local d u q x y b
                ==> ?n. MEM n l /\ (y == &n) (mod &q)`,
  ASM_SMT_TAC[BEAL_PAIR_FIFTH_SPLIT_RESIDUE; beal_pair_fifth_split_cls]);;

(* ------------------------------------------------------------------------- *)
(* A class of y is excluded by a root r of phi: X = c25 + (r - 1) y0 is the  *)
(* residue of x + r y on the class, c that of (r - 1)^d (1 + r)^u.           *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_SPLIT_DEADCLS = prove
 (`!d u q k r c zc b0 c25 y0 X0 zt l.
        prime q
        ==> 3 * k + 1 = q
        ==> (1 + r + r EXP 2 + r EXP 3 + r EXP 4) MOD q = 0
        ==> 1 <= r
        ==> ((r - 1) EXP d * (1 + r) EXP u) MOD q = c
        ==> (c EXP k) MOD q = zc
        ==> (25 EXP d * b0 EXP 3) MOD q = c25
        ==> (c25 + (r - 1) * y0) MOD q = X0
        ==> (X0 EXP k) MOD q = zt
        ==> ~(zt = 0)
        ==> ~(zt = zc)
        ==> beal_pair_fifth_split_cls d u q b0 l y0`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[beal_pair_fifth_split_cls; beal_pair_fifth_local] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `&r:int`)))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC BEAL_PAIR_FIFTH_SPLIT_ROOT THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `a:int`)] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  SUBGOAL_THEN `(&X0:int == &c * a pow 3) (mod &q)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&r:int) - &1 = &(r - 1)` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY (fun t -> UNDISCH_TAC t THEN
                DISCH_THEN(MP_TAC o MATCH_MP BEAL_PAIR_FIFTH_SPLIT_MOD_CONG))
     [`((r - 1) EXP d * (1 + r) EXP u) MOD q = c`;
      `(25 EXP d * b0 EXP 3) MOD q = c25`;
      `(c25 + (r - 1) * y0) MOD q = X0`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL;
                GSYM INT_OF_NUM_POW] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o SPEC `3` o MATCH_MP INT_CONG_POW o
      check (fun th -> free_in `b:int` (concl th) &&
                       not (free_in `x:int` (concl th)))) THEN
    MAP_EVERY UNDISCH_TAC
     [`(b:int pow 3 == &b0 pow 3) (mod &q)`;
      `((&r - &1:int) pow d * (&1 + &r) pow u == &c) (mod &q)`;
      `(&25:int pow d * &b0 pow 3 == &c25) (mod &q)`;
      `(&c25 + (&r - &1) * &y0:int == &X0) (mod &q)`;
      `(x + &r * y:int == (&r - &1) pow d * (&1 + &r) pow u * a pow 3)
       (mod &q)`;
      `(x + y:int == &25 pow d * b pow 3) (mod &q)`;
      `(y:int == &y0) (mod &q)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o MATCH_MP INT_CONG_POW) THEN
  REWRITE_TAC[INT_POW_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&X0:int pow k == &zt) (mod &q) /\
                (&c:int pow k == &zc) (mod &q)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_OF_NUM_POW; BEAL_PAIR_FIFTH_SPLIT_MOD_CONG];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&zt:int == &0) (mod &q) \/ (&zt:int == &zc) (mod &q)`
  MP_TAC THENL
   [MP_TAC(SPECL [`q:num`; `3`; `k:num`] BEAL_PAIR_FIFTH_SPLIT_FERMAT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:int`) THEN
    MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(&X0:int pow k == &c pow k * a pow 3 pow k) (mod &q)`;
      `(&X0:int pow k == &zt) (mod &q)`;
      `(&c:int pow k == &zc) (mod &q)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM num_congruent; CONG] THEN
  ASM_SMT_TAC[MOD_MOD_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Scaling, and the three forms of the conclusion.                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_SPLIT_SCALE = prove
 (`!d u q (x:int) (y:int) (b:int) (v:int).
        beal_pair_fifth_local d u q x y b
        ==> beal_pair_fifth_local d u q (v pow 3 * x) (v pow 3 * y) (v * b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pair_fifth_local] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_POW_MUL] THEN POP_ASSUM(K ALL_TAC) THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    X_GEN_TAC `r:int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:int`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN EXISTS_TAC `v * a:int` THEN
    REWRITE_TAC[INT_POW_MUL] THEN POP_ASSUM MP_TAC THEN
    CONV_TAC INTEGER_RULE]);;

let BEAL_PAIR_FIFTH_SPLIT_INVERSE = prove
 (`!q (b:int). prime q /\ ~(&q divides b) ==> ?v. (v * b == &1) (mod &q)`,
  ASM_SMT_TAC[INT_CONG_SOLVE; INT_COPRIME_SYM; INT_PRIME_COPRIME_EQ;
    INT_PRIME]);;

let BEAL_PAIR_FIFTH_SPLIT_UNSCALE = prove
 (`!(q:int) v b z.
        (v * b == &1) (mod q) /\ q divides v pow 3 * z ==> q divides z`,
  CONV_TAC INTEGER_RULE);;

let BEAL_PAIR_FIFTH_SPLIT_TOP_B = prove
 (`!d u q.
        prime q /\
        (!(x:int) (y:int) (b:int).
            (b == &1) (mod &q) /\ beal_pair_fifth_local d u q x y b
            ==> ?n. MEM n [] /\ (y == &n) (mod &q))
        ==> !(x:int) (y:int) (b:int).
                beal_pair_fifth_local d u q x y b ==> &q divides b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `(&q:int) divides b` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_FIFTH_SPLIT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `v:int`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:int` o MATCH_MP
    BEAL_PAIR_FIFTH_SPLIT_SCALE) THEN
  ASM_MESON_TAC[]);;

let BEAL_PAIR_FIFTH_SPLIT_TOP_XY = prove
 (`!d u q.
        prime q /\
        (!(x:int) (y:int) (b:int).
            (b == &1) (mod &q) /\ beal_pair_fifth_local d u q x y b
            ==> ?n. MEM n [] /\ (y == &n) (mod &q)) /\
        (!(x:int) (y:int) (b:int).
            (b == &0) (mod &q) /\ beal_pair_fifth_local d u q x y b
            ==> ?n. MEM n [0] /\ (y == &n) (mod &q))
        ==> !(x:int) (y:int) (b:int).
                beal_pair_fifth_local d u q x y b
                ==> &q divides x /\ &q divides y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_FIFTH_SPLIT_TOP_B) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:int`; `y:int`; `b:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:int`; `y:int`; `b:int`] o
    check (free_in `[0]` o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[MEM; UNWIND_THM2] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [beal_pair_fifth_local]) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let BEAL_PAIR_FIFTH_SPLIT_TOP_Z = prove
 (`!q. prime q /\
       (!(x:int) (y:int) (b:int).
            (b == &0) (mod &q) /\ beal_pair_fifth_local 0 0 q x y b
            ==> ?n. MEM n [0] /\ (y == &n) (mod &q)) /\
       (!(x:int) (y:int) (b:int).
            (b == &1) (mod &q) /\ beal_pair_fifth_local 0 0 q x y b
            ==> ?n. MEM n [0; 1] /\ (y == &n) (mod &q))
       ==> !(x:int) (y:int) (b:int).
                beal_pair_fifth_local 0 0 q x y b ==> &q divides x * y`,
  GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `(&q:int) divides b` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`x:int`; `y:int`; `b:int`] o
      check (free_in `[0]` o concl)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[MEM; UNWIND_THM2] THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_FIFTH_SPLIT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `v:int`) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SPEC `v:int` o MATCH_MP
    BEAL_PAIR_FIFTH_SPLIT_SCALE) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`(v:int) pow 3 * x`; `(v:int) pow 3 * y`; `v * b:int`] o
    check (free_in `[0; 1]` o concl)) THEN
  ASM_REWRITE_TAC[MEM] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [beal_pair_fifth_local]) THEN
  REWRITE_TAC[INT_POW; INT_MUL_LID] THEN DISCH_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `(&q:int) divides y`
     (fun th -> MP_TAC th THEN CONV_TAC INTEGER_RULE) THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_SPLIT_UNSCALE THEN
    MAP_EVERY EXISTS_TAC [`v:int`; `b:int`] THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    SUBGOAL_THEN `(&q:int) divides x`
     (fun th -> MP_TAC th THEN CONV_TAC INTEGER_RULE) THEN
    MATCH_MP_TAC BEAL_PAIR_FIFTH_SPLIT_UNSCALE THEN
    MAP_EVERY EXISTS_TAC [`v:int`; `b:int`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `3` o MATCH_MP INT_CONG_POW o
      check (fun th -> not (free_in `x:int` (concl th)) &&
                       free_in `b:int` (concl th) &&
                       not (is_neg (concl th)))) THEN
    REWRITE_TAC[INT_POW_ONE] THEN
    MAP_EVERY UNDISCH_TAC
     [`((v:int) pow 3 * y == &1) (mod &q)`;
      `((v:int) pow 3 * x + v pow 3 * y == (v * b) pow 3) (mod &q)`] THEN
    SPEC_TAC(`(v * b:int) pow 3`,`t:int`) THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The OCaml side: the cubic characters modulo q and the enumeration of the  *)
(* classes of y modulo q for b = 0 and b = 1.                                *)
(* ------------------------------------------------------------------------- *)

let rec beal_pfs_powmod b e m =
  if e = 0 then 1 mod m else
  let h = beal_pfs_powmod b (e / 2) m in
  let h2 = (h * h) mod m in
  if e mod 2 = 1 then (h2 * (b mod m)) mod m else h2;;

(* the least primitive root modulo the prime q *)

let beal_pfs_primroot q =
  let rec factors n d acc =
    if n = 1 then acc else
    if d * d > n then (if mem n acc then acc else n :: acc) else
    if n mod d = 0 then factors (n / d) d (if mem d acc then acc else d :: acc)
    else factors n (d + 1) acc in
  let fs = factors (q - 1) 2 [] in
  let rec go g =
    if forall (fun f -> beal_pfs_powmod g ((q - 1) / f) q <> 1) fs then g
    else go (g + 1) in
  go 2;;

(* a lemma with its quantifiers stripped, and its variables *)

let beal_pfs_sp th =
  let vs,_ = strip_forall(concl th) in (vs,SPECL vs th);;

let beal_pfs_inst (vs,th) tms =
  let rec zp ts vs = match ts with
      [] -> []
    | t::ts' -> (t,hd vs) :: zp ts' (tl vs) in
  INST (zp tms vs) th;;

(* discharge an antecedent that is a closed formula of numeral arithmetic *)

let beal_pfs_arith th = MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th))));;

let beal_pfs_var s = mk_var(s,`:num`);;

(* For the prime q = 3 k + 1: the values t^k mod q for 0 < t < q (ordinary   *)
(* OCaml) and the theorems |- (t EXP k) MOD q = z, along the powers of a     *)
(* primitive root.                                                           *)

let beal_pfs_chi =
  let memo : (int,int array * thm array) Hashtbl.t = Hashtbl.create 20 in
  let chain_sp = beal_pfs_sp BEAL_PAIR_FIFTH_SPLIT_CHAIN in
  let exp_tm = `(EXP):num->num->num` and mod_tm = `(MOD):num->num->num`
  and mul_tm = `( * ):num->num->num` in
  fun q ->
    try Hashtbl.find memo q with Not_found ->
    let num = mk_small_numeral and v = beal_pfs_var in
    let k = (q - 1) / 3 in
    let g = beal_pfs_primroot q in
    let z1 = beal_pfs_powmod g k q in
    let powk t = NUM_REDUCE_CONV
      (mk_binop mod_tm (mk_binop exp_tm (num t) (num k)) (num q)) in
    let mulq a b = NUM_REDUCE_CONV
      (mk_binop mod_tm (mk_binop mul_tm (num a) (num b)) (num q)) in
    (* q k g z1 a b za zb *)
    let th0 = MP (beal_pfs_inst chain_sp [num q; num k; num g; num z1])
                 (powk g) in
    let zs = [1; z1; (z1 * z1) mod q] in
    let zmul = map (fun za -> za,mulq z1 za) zs in
    let vals = Array.make q 0 and ths = Array.make q TRUTH in
    vals.(1) <- 1; ths.(1) <- powk 1;
    let a = ref 1 in
    for i = 1 to q - 2 do
      let b = (g * !a) mod q in
      let za = vals.(!a) in
      let zb = (z1 * za) mod q in
      let th1 = INST [num (!a),v "a"; num b,v "b"; num za,v "za";
                      num zb,v "zb"] th0 in
      ths.(b) <- MP (MP (MP th1 (mulq g (!a))) (assoc za zmul)) ths.(!a);
      vals.(b) <- zb; a := b
    done;
    (Hashtbl.add memo q (vals,ths); (vals,ths));;

(* For exponents d, u, a prime q = 1 (mod 15) and a root of phi modulo q:    *)
(* the function that gives, for b0 = 0 or 1 and the list l of the classes of *)
(* y that are not excluded, the theorem                                      *)
(* |- !x y b. (b == &b0) (mod &q) /\ beal_pair_fifth_local d u q x y b       *)
(*            ==> ?n. MEM n l /\ (y == &n) (mod &q)                          *)
(* Every other class of y is excluded by one of the four roots root^j: the   *)
(* number x + root^j y is not zero and its cubic character is not that of    *)
(* (root^j - 1)^d (1 + root^j)^u.                                            *)

let beal_pfs_classes =
  let dead_sp = beal_pfs_sp BEAL_PAIR_FIFTH_SPLIT_DEADCLS
  and exc_sp = beal_pfs_sp BEAL_PAIR_FIFTH_SPLIT_EXC
  and step_sp = beal_pfs_sp BEAL_PAIR_FIFTH_SPLIT_STEP
  and comb_sp = beal_pfs_sp BEAL_PAIR_FIFTH_SPLIT_COMB in
  let cls_c = `beal_pair_fifth_split_cls` and prime_c = `prime`
  and suc_c = `SUC` and lv = `l:num list` and num_ty = `:num` in
  fun d u q root ->
    let num = mk_small_numeral and v = beal_pfs_var in
    let k = (q - 1) / 3 in
    let (chi,chith) = beal_pfs_chi q in
    let prime_th = EQT_ELIM(PRIME_CONV(mk_comb(prime_c,num q))) in
    (* d u q k r c zc b0 c25 y0 X0 zt l *)
    let pre = Array.init 4 (fun j ->
      let r = beal_pfs_powmod root (j + 1) q in
      let rec pw x e = if e = 0 then 1 else (x * pw x (e - 1)) mod q in
      let c = (pw (r - 1) d * pw (1 + r) u) mod q in
      let th0 = beal_pfs_inst dead_sp
        [num d; num u; num q; num k; num r; num c; num chi.(c)] in
      let th1 = beal_pfs_arith (beal_pfs_arith (beal_pfs_arith
                 (beal_pfs_arith (MP th0 prime_th)))) in
      (r,chi.(c),MP th1 chith.(c))) in
    fun b0 (exc : int list) ->
      let c25 = (if d = 0 then 1 else 25 mod q) * b0 mod q in
      let ltm = mk_list(map num exc,num_ty) in
      let pre' = Array.map (fun (r,zc,th) ->
        (r,zc,beal_pfs_arith
           (INST [num b0,v "b0"; num c25,v "c25"; ltm,lv] th))) pre in
      let cls y0 =
        if mem y0 exc then
          let th0 = beal_pfs_inst exc_sp
            [num d; num u; num q; num b0; ltm; num y0] in
          MP th0 (EQT_ELIM((REWRITE_CONV[MEM] THENC NUM_REDUCE_CONV)
                            (lhand(concl th0))))
        else
          let rec find j =
            if j >= 4 then
              failwith ("beal_pfs_classes: the class " ^ string_of_int y0 ^
                        " is not excluded")
            else
              let (r,zc,th) = pre'.(j) in
              let x0 = (c25 + (r - 1) * y0) mod q in
              if x0 <> 0 && chi.(x0) <> zc then
                let zt = chi.(x0) in
                let th0 = INST [num y0,v "y0"; num x0,v "X0"; num zt,v "zt"]
                               th in
                beal_pfs_arith (beal_pfs_arith
                  (MP (beal_pfs_arith th0) chith.(x0)))
              else find (j + 1) in
          find 0 in
      let pred = list_mk_comb(cls_c,[num d; num u; num q; num b0; ltm]) in
      let th = ref (SPEC pred BEAL_PAIR_FIFTH_SPLIT_BASE) in
      for y0 = 0 to q - 1 do
        th := MP (MP (MP (beal_pfs_inst step_sp [pred; num y0; num (y0 + 1)])
                         (NUM_SUC_CONV(mk_comb(suc_c,num y0)))) (!th))
                 (cls y0)
      done;
      MP (beal_pfs_arith (beal_pfs_inst comb_sp
            [num d; num u; num q; num b0; ltm])) (!th);;

(* |- !x y b. beal_pair_fifth_local 0 0 q x y b ==> &q divides x * y *)

let beal_pfs_zero q root =
  let f = beal_pfs_classes 0 0 q root in
  let prime_th = EQT_ELIM(PRIME_CONV(mk_comb(`prime`,mk_small_numeral q))) in
  MATCH_MP BEAL_PAIR_FIFTH_SPLIT_TOP_Z
    (CONJ prime_th (CONJ (f 0 [0]) (f 1 [0; 1])));;

(* |- !x y b. beal_pair_fifth_local d u q x y b ==> &q divides b *)

let beal_pfs_b d u q root =
  let f = beal_pfs_classes d u q root in
  let prime_th = EQT_ELIM(PRIME_CONV(mk_comb(`prime`,mk_small_numeral q))) in
  MATCH_MP BEAL_PAIR_FIFTH_SPLIT_TOP_B (CONJ prime_th (f 1 []));;

(* |- !x y b. beal_pair_fifth_local d u q x y b                              *)
(*            ==> &q divides x /\ &q divides y                               *)

let beal_pfs_xy d u q root =
  let f = beal_pfs_classes d u q root in
  let prime_th = EQT_ELIM(PRIME_CONV(mk_comb(`prime`,mk_small_numeral q))) in
  MATCH_MP BEAL_PAIR_FIFTH_SPLIT_TOP_XY
    (CONJ prime_th (CONJ (f 1 []) (f 0 [0])));;

(* ------------------------------------------------------------------------- *)
(* COMPUTATION: the wheel and the four other checks.                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_WHEEL_PASS = prove
 (`!q (x:int) (y:int) (b:int).
        MEM q [31; 61; 181; 211; 241; 421; 571; 691; 751; 1201] /\
        beal_pair_fifth_local 0 0 q x y b
        ==> &q divides x * y`,
  let ths = map (fun (q,r) -> beal_pfs_zero q r)
   [31,2; 61,9; 181,42; 211,55; 241,87; 421,252; 571,106; 691,89; 751,80;
    1201,105] in
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(fun th ->
    ACCEPT_TAC(tryfind (fun zth -> MATCH_MP zth th) ths)));;

let BEAL_PAIR_FIFTH_CHECK_01 = prove
 (`!(x:int) (y:int) (b:int).
        beal_pair_fifth_local 0 1 61 x y b ==> &61 divides b`,
  ACCEPT_TAC(beal_pfs_b 0 1 61 9));;

let BEAL_PAIR_FIFTH_CHECK_10 = prove
 (`!q (x:int) (y:int) (b:int).
        (q = 31 \/ q = 271) /\ beal_pair_fifth_local 1 0 q x y b
        ==> &q divides b`,
  let ths = [beal_pfs_b 1 0 31 2; beal_pfs_b 1 0 271 10] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(fun th ->
    ACCEPT_TAC(tryfind (fun bth -> MATCH_MP bth th) ths)));;

let BEAL_PAIR_FIFTH_CHECK_02 = prove
 (`!(x:int) (y:int) (b:int).
        beal_pair_fifth_local 0 2 31 x y b
        ==> &31 divides x /\ &31 divides y`,
  ACCEPT_TAC(beal_pfs_xy 0 2 31 2));;

let BEAL_PAIR_FIFTH_CHECK_12 = prove
 (`!(x:int) (y:int) (b:int).
        beal_pair_fifth_local 1 2 31 x y b
        ==> &31 divides x /\ &31 divides y`,
  ACCEPT_TAC(beal_pfs_xy 1 2 31 2));;

let beal_pair_fifth_product_rule_PTH_1 = prove
 (`!(a:int) (b:int) (n:int).
      (?u v. a * u + b * v = &1) /\ a divides n /\ b divides n
      ==> (a * b) divides n`,
  REWRITE_TAC[GSYM int_coprime] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* A rule for products of pairwise coprime numerals: from the theorems       *)
(* |- &q1 divides n, ..., |- &qk divides n (q1, ..., qk numerals) it gives   *)
(* |- &(q1 ... qk) divides n. Coprimality is shown by Bezout coefficients    *)
(* found in OCaml and checked by INT_REDUCE_CONV.                            *)
(* ------------------------------------------------------------------------- *)

let beal_pair_fifth_product_rule =
  let rec egcd a b =
    if b =/ num_0 then (num_1,num_0) else
    let q = quo_num a b in
    let (x,y) = egcd b (a -/ q */ b) in (y,x -/ q */ y) in
  let step th1 th2 =
    let a = lhand(concl th1) and b = lhand(concl th2) in
    let (u,v) = egcd (dest_intconst a) (dest_intconst b) in
    let bez = prove
     (list_mk_exists([`u:int`; `v:int`],
        mk_eq(mk_binop `(+):int->int->int`
               (mk_binop `( * ):int->int->int` a `u:int`)
               (mk_binop `( * ):int->int->int` b `v:int`),`&1:int`)),
      MAP_EVERY EXISTS_TAC [mk_intconst u; mk_intconst v] THEN
      CONV_TAC INT_REDUCE_CONV) in
    CONV_RULE(LAND_CONV INT_REDUCE_CONV)
     (MATCH_MP beal_pair_fifth_product_rule_PTH_1 (CONJ bez (CONJ th1 th2))) in
  fun ths -> end_itlist (fun th acc -> step acc th) (rev ths);;

(* ------------------------------------------------------------------------- *)
(* The five theorems on beal_pair_fifth_conditions.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_PAIR_FIFTH_SPLIT00 = prove
 (`!(x:int) (y:int) (b:int).
        beal_pair_fifth_conditions x y b 0 0
        ==> &2607646983940621856686351 divides x * y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. MEM q [31; 61; 181; 211; 241; 421; 571; 691; 751; 1201]
        ==> &q divides (x * y:int)`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_PAIR_FIFTH_WHEEL_PASS; BEAL_PAIR_FIFTH_CONDITIONS_LOCAL];
    ALL_TAC] THEN
  REWRITE_TAC[MEM; TAUT `p \/ q ==> r <=> (p ==> r) /\ (q ==> r)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  SPEC_TAC(`x * y:int`,`n:int`) THEN GEN_TAC THEN
  DISCH_THEN(ACCEPT_TAC o beal_pair_fifth_product_rule o CONJUNCTS));;

let BEAL_PAIR_FIFTH_SPLIT01 = prove
 (`!(x:int) (y:int) (b:int).
        beal_pair_fifth_conditions x y b 0 1 ==> &61 divides b`,
  ASM_SMT_TAC[BEAL_PAIR_FIFTH_CHECK_01; BEAL_PAIR_FIFTH_CONDITIONS_LOCAL]);;

let BEAL_PAIR_FIFTH_SPLIT10 = prove
 (`!(x:int) (y:int) (b:int).
        beal_pair_fifth_conditions x y b 1 0 ==> &8401 divides b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&31 divides (b:int) /\ &271 divides b` MP_TAC THENL
   [ASM_SMT_TAC[BEAL_PAIR_FIFTH_CHECK_10; BEAL_PAIR_FIFTH_CONDITIONS_LOCAL];
    DISCH_THEN(ACCEPT_TAC o beal_pair_fifth_product_rule o CONJUNCTS)]);;

let BEAL_PAIR_FIFTH_SPLIT02 = prove
 (`!(x:int) (y:int) (b:int). ~beal_pair_fifth_conditions x y b 0 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `31` o MATCH_MP
    BEAL_PAIR_FIFTH_CONDITIONS_LOCAL) THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PAIR_FIFTH_CHECK_02) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [beal_pair_fifth_conditions]) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
   `!p x y:int. coprime(x,y) /\ p divides x /\ p divides y
                ==> p divides &1`)) THEN
  REWRITE_TAC[INT_DIVIDES_ONE] THEN CONV_TAC INT_REDUCE_CONV);;

let BEAL_PAIR_FIFTH_SPLIT12 = prove
 (`!(x:int) (y:int) (b:int). ~beal_pair_fifth_conditions x y b 1 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `31` o MATCH_MP
    BEAL_PAIR_FIFTH_CONDITIONS_LOCAL) THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PAIR_FIFTH_CHECK_12) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [beal_pair_fifth_conditions]) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
   `!p x y:int. coprime(x,y) /\ p divides x /\ p divides y
                ==> p divides &1`)) THEN
  REWRITE_TAC[INT_DIVIDES_ONE] THEN CONV_TAC INT_REDUCE_CONV);;
