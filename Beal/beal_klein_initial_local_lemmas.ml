(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): lemmas for the computation of the   *)
(* local scan of the initial lattice at 4, 5 and 9, first of three files     *)
(* (this one, Beal/beal_klein_initial_local_tools.ml and                     *)
(* Beal/beal_klein_initial_local_run.ml).                                    *)
(*                                                                           *)
(* THIS FILE IS LOADED FROM THE MIDDLE OF Beal/beal_klein_initial_local.ml   *)
(* (through Beal/beal_klein_initial_local_run.ml), after the definitions of  *)
(* the checker there (beal_klein_initial_index ...                           *)
(* beal_klein_initial_check), which it uses. It cannot be loaded alone:      *)
(* load Beal/beal_klein_initial_local.ml.                                    *)
(*                                                                           *)
(* The check is a proof by inference, organized as follows (the statements   *)
(* proved are the definitions of the checker, with exact integers; all       *)
(* reductions modulo n are lemmas of this file).                             *)
(*                                                                           *)
(* 1. One vector. beal_klein_initial_local_val n k B v rq rh rt says that at *)
(*    the vector v the division by 3 of the checker is exact modulo n and    *)
(*    that q, h, t have the residues rq, rh modulo n and rt modulo k;        *)
(*    beal_klein_initial_local_at C B v i that the index into the masks is   *)
(*    the number i (BEAL_KLEIN_INITIAL_LOCAL_AT_OF_VAL).                     *)
(*    BEAL_KLEIN_INITIAL_LOCAL_VAL_INTRO derives the residues from those of  *)
(*    q, h, g3 and of the adjugate of M for a tensor C congruent to B modulo *)
(*    n, residues e with 3 e = g3 and the value modulo k of the quadratic    *)
(*    form of the adjugate at e: the function third of the checker satisfies *)
(*    3 * third x = x + 20 * (x rem 3) (BEAL_KLEIN_INITIAL_LOCAL_THIRD), so  *)
(*    that modulo 4 and 5 it is the division by 3 and modulo 9 it is exact   *)
(*    when 3 divides x. BEAL_KLEIN_INITIAL_LOCAL_VAL_SCALE gives the         *)
(*    residues at any vector congruent to c v from those at v (the forms are *)
(*    homogeneous: BEAL_KLEIN_INITIAL_LOCAL_Q_HOM, _BIGM_HOM, _H_HOM,        *)
(*    _G3_HOM), so that one vector of each class under multiplication by the *)
(*    units modulo n is evaluated.                                           *)
(* 2. One label. beal_klein_initial_local_good C B sl sr v is what the scan  *)
(*    asks of the vector v when sl and sr are sets that contain the vectors  *)
(*    flagged left and right; the scan follows from it at all vectors of the *)
(*    box when the cross products of members of sl and sr are divisible by p *)
(*    (BEAL_KLEIN_INITIAL_LOCAL_SCAN_OF_GOOD). The sets used: no vector, all *)
(*    vectors, the vectors divisible by p, the multiples modulo p of one     *)
(*    vector (beal_klein_initial_local_none, _any, _online).                 *)
(* 3. All labels. beal_klein_initial_local_dok C d is what the check asks of *)
(*    the label d; it holds when d is not relevant, for one of three reasons *)
(*    (BEAL_KLEIN_INITIAL_LOCAL_DOK_NOT), or by the scan.                    *)
(* 4. The forms. BEAL_KLEIN_INITIAL_LOCAL_FORM_BIGM, _ADJ, _H, _G3 and       *)
(*    _EXACT_Q give M, its adjugate, h, g3 and q of a tensor (c1,...,c15) at *)
(*    a vector (x,y,z) as explicit expressions with shared parts (the ten    *)
(*    contractions of the tensor with the vector, the six entries of M, the  *)
(*    six of the adjugate), in the shapes of the steps of the programs of    *)
(*    Beal/beal_klein_initial_local_tools.ml.                                *)
(*                                                                           *)
(* Constants of this file: beal_klein_initial_local_at, _val, _good, _dok,   *)
(* _online, _none, _any. OCaml values: beal_kil_... . Priority: int.         *)
(* ========================================================================= *)

if not (can get_const_type "beal_klein_initial_check") then
  failwith "load Beal/beal_klein_initial_local.ml, not this file"
else ();;

prioritize_num();;
prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* Entrywise congruences.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_SYM = prove
 (`!n u v. beal_klein_ivec_modeq n u v ==> beal_klein_ivec_modeq n v u`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_ivec_modeq] THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_TRANS = prove
 (`!n u v w. beal_klein_ivec_modeq n u v /\ beal_klein_ivec_modeq n v w
             ==> beal_klein_ivec_modeq n u w`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_ivec_modeq] THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_REFL = prove
 (`!n u. beal_klein_ivec_modeq n u u`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_ivec_modeq; INT_CONG_REFL]);;

let BEAL_KLEIN_INITIAL_LOCAL_RESIDUE_CONG = prove
 (`!n (x:int) (y:int). (x == y) (mod &n)
         ==> beal_klein_residue n x = beal_klein_residue n y`,
  SIMP_TAC[beal_klein_residue; GSYM INT_REM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Part 1. The scan at one vector, at one label, and their assembly.         *)
(* ------------------------------------------------------------------------- *)

(* The value of the scan at one vector: the division by 3 is exact modulo n  *)
(* and the index is i.                                                       *)

let beal_klein_initial_local_at = new_definition
 `beal_klein_initial_local_at
        ((n,p,k,mask,left,right):
         num#num#num#num#(beal_klein_iinvdata)list#(beal_klein_iinvdata)list)
        (B:beal_klein_iform) (v:beal_klein_ivec) (i:num) <=>
        beal_klein_ivec_modeq (&n) (beal_klein_iform_g3 B v)
          (beal_klein_ivec_scale (&3) (beal_klein_initial_ghat B v)) /\
        beal_klein_initial_idx (n,p,k,mask,left,right) B v = i`;;

(* What the scan asks of one vector; sl and sr are sets that contain the     *)
(* vectors flagged left and right.                                           *)

let beal_klein_initial_local_good = new_definition
 `beal_klein_initial_local_good
        ((n,p,k,mask,left,right):
         num#num#num#num#(beal_klein_iinvdata)list#(beal_klein_iinvdata)list)
        (B:beal_klein_iform) (sl:beal_klein_ivec->bool)
        (sr:beal_klein_ivec->bool) (v:beal_klein_ivec) <=>
        (beal_klein_ivec_modeq (&n) (beal_klein_iform_g3 B v)
           (beal_klein_ivec_scale (&3) (beal_klein_initial_ghat B v)) /\
         (beal_klein_initial_divisible p v \/
          ODD(mask DIV
              2 EXP (beal_klein_initial_idx (n,p,k,mask,left,right) B v)))) /\
        (beal_klein_initial_flagged n k left
           (beal_klein_initial_idx (n,p,k,mask,left,right) B v) ==> sl v) /\
        (beal_klein_initial_flagged n k right
           (beal_klein_initial_idx (n,p,k,mask,left,right) B v) ==> sr v)`;;

(* What the check asks of one label.                                         *)

let beal_klein_initial_local_dok = new_definition
 `beal_klein_initial_local_dok
        ((n,p,k,mask,left,right):
         num#num#num#num#(beal_klein_iinvdata)list#(beal_klein_iinvdata)list)
        (d:beal_klein_ivec) <=>
        (beal_klein_initial_relevant (n,p,k,mask,left,right) d
         ==> &n divides beal_klein_initial_error d /\
             beal_klein_initial_scan (n,p,k,mask,left,right)
               (beal_klein_initial_tensor n d))`;;

(* Sets of vectors for the flagged ones: the multiples of u modulo p, no     *)
(* vector, all vectors (and beal_klein_initial_divisible p).                 *)

let beal_klein_initial_local_online = new_definition
 `beal_klein_initial_local_online (p:num) (u:beal_klein_ivec)
        (v:beal_klein_ivec) <=>
        ?c:int. beal_klein_ivec_modeq (&p) v (beal_klein_ivec_scale c u)`;;

let beal_klein_initial_local_none = new_definition
 `beal_klein_initial_local_none (v:beal_klein_ivec) <=> F`;;

let beal_klein_initial_local_any = new_definition
 `beal_klein_initial_local_any (v:beal_klein_ivec) <=> T`;;

let BEAL_KLEIN_INITIAL_LOCAL_IMAT_MODEQ_TRANS = prove
 (`!n X Y Z. beal_klein_imat_modeq n X Y /\ beal_klein_imat_modeq n Y Z
             ==> beal_klein_imat_modeq n X Z`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_imat_modeq;
              beal_klein_ivec_modeq] THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_INITIAL_LOCAL_IMAT_MODEQ_DIVIDES = prove
 (`!n k X Y. beal_klein_imat_modeq n X Y /\ k divides n
             ==> beal_klein_imat_modeq k X Y`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_imat_modeq;
              beal_klein_ivec_modeq] THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_INITIAL_LOCAL_INDEX_CONG = prove
 (`!n k (q:int) (h:int) (t:int) (q':int) (h':int) (t':int).
        (q == q') (mod &n) /\ (h == h') (mod &n) /\ (t == t') (mod &k)
        ==> beal_klein_initial_index n k q h t =
            beal_klein_initial_index n k q' h' t'`,
  ASM_SMT_TAC[beal_klein_initial_index;
    BEAL_KLEIN_INITIAL_LOCAL_RESIDUE_CONG]);;

(* The division by 3 of the checker: 3 * third x = x + 20 * (x rem 3).       *)

let BEAL_KLEIN_INITIAL_LOCAL_THIRD = prove
 (`!n (x:int) (e:int).
        ((&n:int) divides &20 \/ (&3:int) divides &n) /\
        (x == &3 * e) (mod &n)
        ==> (x == &3 * beal_klein_initial_third x) (mod &n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_klein_initial_third] THEN
  MP_TAC(SPECL [`x:int`; `&3:int`] INT_DIVISION_SIMP) THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THENL
   [SUBGOAL_THEN
     `&3 * (x div &3 + x rem &3 * &7):int = x + &20 * x rem &3`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      UNDISCH_TAC `(&n:int) divides &20` THEN
      SPEC_TAC(`&20:int`,`d:int`) THEN CONV_TAC INTEGER_RULE];
    SUBGOAL_THEN `x rem &3 = &0` ASSUME_TAC THENL
     [REWRITE_TAC[INT_REM_EQ_0] THEN
      UNDISCH_TAC `(x:int == &3 * e) (mod &n)` THEN
      UNDISCH_TAC `(&3:int) divides &n` THEN
      SPEC_TAC(`&3:int`,`d:int`) THEN CONV_TAC INTEGER_RULE;
      ASM_SMT_TAC[INT_CONG_REFL]]]);;

(* The residues of q, h and t at a vector, with the exact division by 3.     *)

let beal_klein_initial_local_val = new_definition
 `beal_klein_initial_local_val (n:num) (k:num) (B:beal_klein_iform)
        (v:beal_klein_ivec) (rq:int) (rh:int) (rt:int) <=>
        beal_klein_ivec_modeq (&n) (beal_klein_iform_g3 B v)
          (beal_klein_ivec_scale (&3) (beal_klein_initial_ghat B v)) /\
        (beal_klein_iform_q B v == rq) (mod &n) /\
        (beal_klein_iform_h B v == rh) (mod &n) /\
        (beal_klein_initial_that B v == rt) (mod &k)`;;

(* They are found from the residues of q, h, g3 and of the adjugate of M for *)
(* a tensor C congruent to B, from residues e with 3 e = g3 and from the     *)
(* quadratic form of the adjugate at e. The first hypothesis is the          *)
(* cancellation property of a valid configuration.                           *)

let BEAL_KLEIN_INITIAL_LOCAL_VAL_INTRO = prove
 (`!n k B C v (rq:int) (rh:int) (g1:int) (g2:int) (g3:int)
    A (e1:int) (e2:int) (e3:int) (rt:int).
        (!x:int. &n divides &3 * x ==> &k divides x) /\
        ((&n:int) divides &20 \/ (&3:int) divides &n) /\
        beal_klein_iform_modeq (&n) B C /\
        (beal_klein_iform_q C v == rq) (mod &n) /\
        (beal_klein_iform_h C v == rh) (mod &n) /\
        beal_klein_ivec_modeq (&n) (beal_klein_iform_g3 C v) (g1,g2,g3) /\
        beal_klein_imat_modeq (&n)
          (beal_klein_imat_adj (beal_klein_iform_bigm C v)) A /\
        (&3 * e1 == g1) (mod &n) /\ (&3 * e2 == g2) (mod &n) /\
        (&3 * e3 == g3) (mod &n) /\
        (beal_klein_ivec_dot (e1,e2,e3)
           (beal_klein_imat_mulvec A (e1,e2,e3)) == rt) (mod &k)
        ==> beal_klein_initial_local_val n k B v rq rh rt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(&k:int) divides &n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_DIVIDES_LMUL; INT_DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x1 x2 x3:int. beal_klein_iform_g3 B v = (x1,x2,x3)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  MP_TAC(SPECL [`&n:int`; `B:beal_klein_iform`; `C:beal_klein_iform`;
                `v:beal_klein_ivec`; `v:beal_klein_ivec`]
               BEAL_KLEIN_ISMAP_MODEQ_G3) THEN
  ASM_REWRITE_TAC[BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_REFL] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&n:int`; `(x1,x2,x3):beal_klein_ivec`;
                `beal_klein_iform_g3 C v`; `(g1,g2,g3):beal_klein_ivec`]
               BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_TRANS) THEN
  ASM_REWRITE_TAC[beal_klein_ivec_modeq] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(x1 == &3 * e1) (mod &n) /\ (x2 == &3 * e2) (mod &n) /\
    (x3 == &3 * e3) (mod &n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_CONG_TRANS; INT_CONG_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x1 == &3 * beal_klein_initial_third x1) (mod &n) /\
    (x2 == &3 * beal_klein_initial_third x2) (mod &n) /\
    (x3 == &3 * beal_klein_initial_third x3) (mod &n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_KLEIN_INITIAL_LOCAL_THIRD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(beal_klein_initial_third x1 == e1) (mod &k) /\
    (beal_klein_initial_third x2 == e2) (mod &k) /\
    (beal_klein_initial_third x3 == e3) (mod &k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_CONG] THEN ASM_SMT_TAC[INT_SUB_LDISTRIB; INT_CONG;
     INT_CONG_TRANS; INT_CONG_SYM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_klein_initial_local_val; beal_klein_initial_ghat;
    beal_klein_initial_that] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[beal_klein_ivec_scale; beal_klein_ivec_modeq];
    MATCH_MP_TAC INT_CONG_TRANS THEN
    EXISTS_TAC `beal_klein_iform_q C v` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_KLEIN_ISMAP_MODEQ_Q THEN
    ASM_REWRITE_TAC[BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_REFL];
    MATCH_MP_TAC INT_CONG_TRANS THEN
    EXISTS_TAC `beal_klein_iform_h C v` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BEAL_KLEIN_ISMAP_MODEQ_H THEN
    ASM_REWRITE_TAC[BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC INT_CONG_TRANS THEN
  EXISTS_TAC
   `beal_klein_ivec_dot (e1,e2,e3)
      (beal_klein_imat_mulvec A (e1,e2,e3))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_KLEIN_ISMAP_MODEQ_DOT THEN
  ASM_SIMP_TAC[beal_klein_ivec_modeq] THEN
  MATCH_MP_TAC BEAL_KLEIN_ISMAP_MODEQ_MULVEC THEN
  ASM_SIMP_TAC[beal_klein_ivec_modeq] THEN
  MATCH_MP_TAC BEAL_KLEIN_INITIAL_LOCAL_IMAT_MODEQ_DIVIDES THEN
  EXISTS_TAC `&n:int` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC BEAL_KLEIN_INITIAL_LOCAL_IMAT_MODEQ_TRANS THEN
  ASM_SMT_TAC[beal_klein_ivec_modeq; BEAL_KLEIN_ISMAP_MODEQ_ADJ;
    BEAL_KLEIN_ISMAP_MODEQ_BIGM; BEAL_KLEIN_INITIAL_LOCAL_IVEC_MODEQ_REFL]);;

let BEAL_KLEIN_INITIAL_LOCAL_AT_OF_VAL = prove
 (`!n p k mask left right B v (rq:int) (rh:int) (rt:int) i.
        beal_klein_initial_local_val n k B v rq rh rt /\
        beal_klein_initial_index n k rq rh rt = i
        ==> beal_klein_initial_local_at (n,p,k,mask,left,right) B v i`,
  ASM_SMT_TAC[beal_klein_initial_local_val; beal_klein_initial_local_at;
    beal_klein_initial_idx; BEAL_KLEIN_INITIAL_LOCAL_INDEX_CONG]);;

(* Homogeneity: q, M, h, g3 at c v are c^4 q, c^2 M, c^6 h, c^5 g3 at v, so  *)
(* that the residues at a vector congruent to c v are c^4 q, c^6 h, c^14 t.  *)
(* One vector of each class under multiplication by the units modulo n       *)
(* serves the whole class.                                                   *)

let BEAL_KLEIN_INITIAL_LOCAL_HOM_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(BEAL_KLEIN_IFORM_DEFS @ BEAL_KLEIN_IMAT_DEFS @
              BEAL_KLEIN_IVEC_DEFS) THEN
  REWRITE_TAC[PAIR_EQ] THEN CONV_TAC INT_RING;;

let BEAL_KLEIN_INITIAL_LOCAL_Q_HOM = prove
 (`!B v c. beal_klein_iform_q B (beal_klein_ivec_scale c v) =
           c pow 4 * beal_klein_iform_q B v`,
  BEAL_KLEIN_INITIAL_LOCAL_HOM_TAC);;

let BEAL_KLEIN_INITIAL_LOCAL_PARTIAL_HOM = prove
 (`(!B v c. beal_klein_iform_partial_x B (beal_klein_ivec_scale c v) =
            beal_klein_imat_scale c (beal_klein_iform_partial_x B v)) /\
   (!B v c. beal_klein_iform_partial_y B (beal_klein_ivec_scale c v) =
            beal_klein_imat_scale c (beal_klein_iform_partial_y B v)) /\
   (!B v c. beal_klein_iform_partial_z B (beal_klein_ivec_scale c v) =
            beal_klein_imat_scale c (beal_klein_iform_partial_z B v))`,
  REPEAT CONJ_TAC THEN BEAL_KLEIN_INITIAL_LOCAL_HOM_TAC);;

let BEAL_KLEIN_INITIAL_LOCAL_BIGM_HOM = prove
 (`!B v c. beal_klein_iform_bigm B (beal_klein_ivec_scale c v) =
           beal_klein_imat_scale (c pow 2) (beal_klein_iform_bigm B v)`,
  BEAL_KLEIN_INITIAL_LOCAL_HOM_TAC);;

let BEAL_KLEIN_INITIAL_LOCAL_ADJ_SCALE = prove
 (`!M s. beal_klein_imat_adj (beal_klein_imat_scale s M) =
         beal_klein_imat_scale (s pow 2) (beal_klein_imat_adj M)`,
  BEAL_KLEIN_INITIAL_LOCAL_HOM_TAC);;

let BEAL_KLEIN_INITIAL_LOCAL_DET_SCALE = prove
 (`!M s. beal_klein_imat_det (beal_klein_imat_scale s M) =
         s pow 3 * beal_klein_imat_det M`,
  BEAL_KLEIN_INITIAL_LOCAL_HOM_TAC);;

let BEAL_KLEIN_INITIAL_LOCAL_DOT_SCALE2 = prove
 (`!X Y a b. beal_klein_imat_dot (beal_klein_imat_scale a X)
                                 (beal_klein_imat_scale b Y) =
             (a * b) * beal_klein_imat_dot X Y`,
  BEAL_KLEIN_INITIAL_LOCAL_HOM_TAC);;

let BEAL_KLEIN_INITIAL_LOCAL_H_HOM = prove
 (`!B v c. beal_klein_iform_h B (beal_klein_ivec_scale c v) =
           c pow 6 * beal_klein_iform_h B v`,
  ASM_SMT_TAC[beal_klein_iform_h; BEAL_KLEIN_INITIAL_LOCAL_BIGM_HOM;
    BEAL_KLEIN_INITIAL_LOCAL_DET_SCALE]);;

let BEAL_KLEIN_INITIAL_LOCAL_G3_HOM = prove
 (`!B v c. beal_klein_iform_g3 B (beal_klein_ivec_scale c v) =
           beal_klein_ivec_scale (c pow 5) (beal_klein_iform_g3 B v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_iform_g3; BEAL_KLEIN_INITIAL_LOCAL_BIGM_HOM;
    BEAL_KLEIN_INITIAL_LOCAL_PARTIAL_HOM; BEAL_KLEIN_INITIAL_LOCAL_ADJ_SCALE;
    BEAL_KLEIN_IMAT_TRANSPOSE_SCALE; BEAL_KLEIN_INITIAL_LOCAL_DOT_SCALE2;
    beal_klein_ivec_scale; PAIR_EQ] THEN CONV_TAC INT_RING);;

let BEAL_KLEIN_INITIAL_LOCAL_THAT_HOM = prove
 (`!A g a b. beal_klein_ivec_dot (beal_klein_ivec_scale a g)
               (beal_klein_imat_mulvec (beal_klein_imat_scale b A)
                 (beal_klein_ivec_scale a g)) =
             (a pow 2 * b) *
             beal_klein_ivec_dot g (beal_klein_imat_mulvec A g)`,
  ASM_SMT_TAC[BEAL_KLEIN_IVEC_SCALE_DOT; BEAL_KLEIN_IVEC_DOT_SCALE;
    BEAL_KLEIN_IMAT_MULVEC_SCALE; BEAL_KLEIN_IMAT_SCALE_MULVEC]);;

let BEAL_KLEIN_INITIAL_LOCAL_IFORM_MODEQ_REFL = prove
 (`!n B. beal_klein_iform_modeq n B B`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_iform_modeq; INT_CONG_REFL]);;

let BEAL_KLEIN_INITIAL_LOCAL_VAL_SCALE = prove
 (`!n k B v w (c:int) (rq:int) (rh:int) (rt:int) (rq':int) (rh':int)
    (rt':int).
        (!x:int. &n divides &3 * x ==> &k divides x) /\
        ((&n:int) divides &20 \/ (&3:int) divides &n) /\
        beal_klein_initial_local_val n k B v rq rh rt /\
        beal_klein_ivec_modeq (&n) w (beal_klein_ivec_scale c v) /\
        (c pow 4 * rq == rq') (mod &n) /\ (c pow 6 * rh == rh') (mod &n) /\
        (c pow 14 * rt == rt') (mod &k)
        ==> beal_klein_initial_local_val n k B w rq' rh' rt'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_klein_initial_local_val] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(&k:int) divides &n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_DIVIDES_LMUL; INT_DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(beal_klein_iform_q B w == c pow 4 * beal_klein_iform_q B v) (mod &n) /\
    (beal_klein_iform_h B w == c pow 6 * beal_klein_iform_h B v) (mod &n) /\
    beal_klein_ivec_modeq (&n) (beal_klein_iform_g3 B w)
      (beal_klein_ivec_scale (c pow 5) (beal_klein_iform_g3 B v)) /\
    beal_klein_imat_modeq (&n)
      (beal_klein_imat_adj (beal_klein_iform_bigm B w))
      (beal_klein_imat_scale ((c pow 2) pow 2)
        (beal_klein_imat_adj (beal_klein_iform_bigm B v)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM BEAL_KLEIN_INITIAL_LOCAL_Q_HOM;
      GSYM BEAL_KLEIN_INITIAL_LOCAL_H_HOM;
      GSYM BEAL_KLEIN_INITIAL_LOCAL_G3_HOM;
      GSYM BEAL_KLEIN_INITIAL_LOCAL_ADJ_SCALE;
      GSYM BEAL_KLEIN_INITIAL_LOCAL_BIGM_HOM; BEAL_KLEIN_ISMAP_MODEQ_Q;
      BEAL_KLEIN_ISMAP_MODEQ_H; BEAL_KLEIN_ISMAP_MODEQ_G3;
      BEAL_KLEIN_ISMAP_MODEQ_ADJ; BEAL_KLEIN_ISMAP_MODEQ_BIGM;
      BEAL_KLEIN_INITIAL_LOCAL_IFORM_MODEQ_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x1 x2 x3:int. beal_klein_iform_g3 B v = (x1,x2,x3)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  SUBGOAL_THEN `?y1 y2 y3:int. beal_klein_iform_g3 B w = (y1,y2,y3)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  UNDISCH_TAC
   `beal_klein_ivec_modeq (&n) (beal_klein_iform_g3 B v)
      (beal_klein_ivec_scale (&3) (beal_klein_initial_ghat B v))` THEN
  UNDISCH_TAC
   `beal_klein_ivec_modeq (&n) (beal_klein_iform_g3 B w)
      (beal_klein_ivec_scale (c pow 5) (beal_klein_iform_g3 B v))` THEN
  ASM_REWRITE_TAC[beal_klein_initial_ghat; beal_klein_ivec_scale;
                  beal_klein_ivec_modeq] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(y1 == &3 * (c pow 5 * beal_klein_initial_third x1)) (mod &n) /\
    (y2 == &3 * (c pow 5 * beal_klein_initial_third x2)) (mod &n) /\
    (y3 == &3 * (c pow 5 * beal_klein_initial_third x3)) (mod &n)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC(INTEGER_RULE
     `!x:int. (y == a * x) (mod n) /\ (x == d * t) (mod n)
              ==> (y == d * (a * t)) (mod n)`) THENL
     [EXISTS_TAC `x1:int`; EXISTS_TAC `x2:int`; EXISTS_TAC `x3:int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(beal_klein_initial_third y1 ==
     c pow 5 * beal_klein_initial_third x1) (mod &k) /\
    (beal_klein_initial_third y2 ==
     c pow 5 * beal_klein_initial_third x2) (mod &k) /\
    (beal_klein_initial_third y3 ==
     c pow 5 * beal_klein_initial_third x3) (mod &k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_CONG] THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[INT_SUB_LDISTRIB; GSYM INT_CONG] THEN
    ASM_SMT_TAC[INT_CONG_TRANS; INT_CONG_SYM; BEAL_KLEIN_INITIAL_LOCAL_THIRD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_klein_initial_ghat; beal_klein_initial_that;
    BEAL_KLEIN_INITIAL_LOCAL_THIRD] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `c pow 4 * rq:int` THEN
    ASM_SMT_TAC[INT_CONG_TRANS; INT_CONG_LMUL];
    MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `c pow 6 * rh:int` THEN
    ASM_SMT_TAC[INT_CONG_TRANS; INT_CONG_LMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC INT_CONG_TRANS THEN EXISTS_TAC `c pow 14 * rt:int` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC INT_CONG_TRANS THEN
  EXISTS_TAC
   `beal_klein_ivec_dot
     (beal_klein_ivec_scale (c pow 5)
       (beal_klein_initial_third x1,beal_klein_initial_third x2,
        beal_klein_initial_third x3))
     (beal_klein_imat_mulvec
       (beal_klein_imat_scale ((c pow 2) pow 2)
         (beal_klein_imat_adj (beal_klein_iform_bigm B v)))
       (beal_klein_ivec_scale (c pow 5)
         (beal_klein_initial_third x1,beal_klein_initial_third x2,
          beal_klein_initial_third x3)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[beal_klein_ivec_scale; beal_klein_ivec_modeq;
     BEAL_KLEIN_ISMAP_MODEQ_DOT; BEAL_KLEIN_ISMAP_MODEQ_MULVEC;
     BEAL_KLEIN_INITIAL_LOCAL_IMAT_MODEQ_DIVIDES];
    REWRITE_TAC[BEAL_KLEIN_INITIAL_LOCAL_THAT_HOM] THEN
    SUBGOAL_THEN `((c:int) pow 5) pow 2 * (c pow 2) pow 2 = c pow 14`
    SUBST1_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
    ASM_SMT_TAC[INT_CONG_LMUL; beal_klein_initial_that;
      beal_klein_initial_ghat]]);;

let BEAL_KLEIN_INITIAL_LOCAL_MODEQ_SCALE_INTRO = prove
 (`!n (w1:int) (w2:int) (w3:int) (c:int) (v1:int) (v2:int) (v3:int).
        (w1 == c * v1) (mod n) /\ (w2 == c * v2) (mod n) /\
        (w3 == c * v3) (mod n)
        ==> beal_klein_ivec_modeq n (w1,w2,w3)
              (beal_klein_ivec_scale c (v1,v2,v3))`,
  SIMP_TAC[beal_klein_ivec_scale; beal_klein_ivec_modeq]);;

(* From the value at a vector to what the scan asks there. The index i is a  *)
(* numeral in the uses: the bit of the mask and the two flags are closed     *)
(* facts about i.                                                            *)

let BEAL_KLEIN_INITIAL_LOCAL_GOOD_INTRO = prove
 (`!n p k mask left right B sl sr v i.
        beal_klein_initial_local_at (n,p,k,mask,left,right) B v i /\
        (beal_klein_initial_divisible p v \/ ODD(mask DIV 2 EXP i)) /\
        (beal_klein_initial_flagged n k left i ==> sl v) /\
        (beal_klein_initial_flagged n k right i ==> sr v)
        ==> beal_klein_initial_local_good (n,p,k,mask,left,right) B sl sr v`,
  ASM_SMT_TAC[beal_klein_initial_local_at; beal_klein_initial_local_good]);;

(* The eight forms in which it is used: the bit is set or the vector is      *)
(* divisible by p; the index is not flagged or the vector is in the set.     *)

let BEAL_KLEIN_INITIAL_LOCAL_GOOD_FORMS =
  let at = `beal_klein_initial_local_at (n,p,k,mask,left,right) B v i`
  and good =
    `beal_klein_initial_local_good (n,p,k,mask,left,right) B sl sr v`
  and hb = [`ODD(mask DIV 2 EXP i)`;
            `beal_klein_initial_divisible p (v:beal_klein_ivec)`]
  and hl = [`~beal_klein_initial_flagged n k left i`;
            `(sl:beal_klein_ivec->bool) v`]
  and hr = [`~beal_klein_initial_flagged n k right i`;
            `(sr:beal_klein_ivec->bool) v`] in
  let mk b l r =
    prove(itlist (curry mk_imp) [at; el b hb; el l hl; el r hr] good,
          REPEAT STRIP_TAC THEN
          MATCH_MP_TAC BEAL_KLEIN_INITIAL_LOCAL_GOOD_INTRO THEN
          EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]) in
  Array.init 8 (fun j -> mk (j / 4) ((j / 2) mod 2) (j mod 2));;

let BEAL_KLEIN_INITIAL_LOCAL_SCAN_OF_GOOD = prove
 (`!n p k mask left right B sl sr.
        (!v. beal_klein_initial_inbox n v
             ==> beal_klein_initial_local_good (n,p,k,mask,left,right) B
                   sl sr v) /\
        (!v w. sl v /\ sr w
               ==> beal_klein_initial_divisible p (beal_klein_ivec_cross v w))
        ==> beal_klein_initial_scan (n,p,k,mask,left,right) B`,
  ASM_SMT_TAC[beal_klein_initial_scan; beal_klein_initial_local_good]);;

(* The five pairs of sets that are used.                                     *)

let BEAL_KLEIN_INITIAL_LOCAL_PAIR_NONE_ANY = prove
 (`!p v w. beal_klein_initial_local_none v /\ beal_klein_initial_local_any w
           ==> beal_klein_initial_divisible p (beal_klein_ivec_cross v w)`,
  REWRITE_TAC[beal_klein_initial_local_none]);;

let BEAL_KLEIN_INITIAL_LOCAL_PAIR_ANY_NONE = prove
 (`!p v w. beal_klein_initial_local_any v /\ beal_klein_initial_local_none w
           ==> beal_klein_initial_divisible p (beal_klein_ivec_cross v w)`,
  REWRITE_TAC[beal_klein_initial_local_none]);;

let BEAL_KLEIN_INITIAL_LOCAL_PAIR_DIV_ANY = prove
 (`!p v w. beal_klein_initial_divisible p v /\ beal_klein_initial_local_any w
           ==> beal_klein_initial_divisible p (beal_klein_ivec_cross v w)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_initial_divisible;
              beal_klein_ivec_cross; beal_klein_initial_local_any] THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_INITIAL_LOCAL_PAIR_ANY_DIV = prove
 (`!p v w. beal_klein_initial_local_any v /\ beal_klein_initial_divisible p w
           ==> beal_klein_initial_divisible p (beal_klein_ivec_cross v w)`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_initial_divisible;
              beal_klein_ivec_cross; beal_klein_initial_local_any] THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_INITIAL_LOCAL_PAIR_ONLINE = prove
 (`!p u v w. beal_klein_initial_local_online p u v /\
             beal_klein_initial_local_online p u w
             ==> beal_klein_initial_divisible p (beal_klein_ivec_cross v w)`,
  REWRITE_TAC[beal_klein_initial_local_online; LEFT_AND_EXISTS_THM;
    RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM; FORALL_PAIR_THM;
    beal_klein_initial_divisible; beal_klein_ivec_cross; beal_klein_ivec_modeq;
    beal_klein_ivec_scale] THEN
  REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE);;

let BEAL_KLEIN_INITIAL_LOCAL_ANY = prove
 (`!v. beal_klein_initial_local_any v`,
  REWRITE_TAC[beal_klein_initial_local_any]);;

let BEAL_KLEIN_INITIAL_LOCAL_ONLINE_INTRO = prove
 (`!p (c:int) (u1:int) (u2:int) (u3:int) (x:int) (y:int) (z:int).
        (x == c * u1) (mod &p) /\ (y == c * u2) (mod &p) /\
        (z == c * u3) (mod &p)
        ==> beal_klein_initial_local_online p (u1,u2,u3) (x,y,z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_klein_initial_local_online] THEN
  EXISTS_TAC `c:int` THEN
  ASM_REWRITE_TAC[beal_klein_ivec_scale; beal_klein_ivec_modeq]);;

(* Labels.                                                                   *)

let BEAL_KLEIN_INITIAL_LOCAL_DOK_YES = prove
 (`!n p k mask left right d.
        &n divides beal_klein_initial_error d /\
        beal_klein_initial_scan (n,p,k,mask,left,right)
          (beal_klein_initial_tensor n d)
        ==> beal_klein_initial_local_dok (n,p,k,mask,left,right) d`,
  SIMP_TAC[beal_klein_initial_local_dok]);;

let BEAL_KLEIN_INITIAL_LOCAL_DOK_NOT = prove
 (`(!n p k mask left right (h:int) (t:int) (j:int).
        ~(&n divides (j pow 2 + t pow 3 - h pow 7))
        ==> beal_klein_initial_local_dok (n,p,k,mask,left,right) (h,t,j)) /\
   (!n p k mask left right (h:int) (t:int) (j:int).
        &p divides j /\ &p divides t
        ==> beal_klein_initial_local_dok (n,p,k,mask,left,right) (h,t,j)) /\
   (!n p k mask left right (h:int) (t:int) (j:int).
        (!u:num. u < n ==> ~(&n divides (j - &u pow 2)))
        ==> beal_klein_initial_local_dok (n,p,k,mask,left,right) (h,t,j))`,
  REWRITE_TAC[beal_klein_initial_local_dok; beal_klein_initial_relevant] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN SIMP_TAC[] THEN MESON_TAC[]);;

let BEAL_KLEIN_INITIAL_LOCAL_CHECK_OF_DOK = prove
 (`!n p k mask left right.
        (!d. beal_klein_initial_inbox n d
             ==> beal_klein_initial_local_dok (n,p,k,mask,left,right) d)
        ==> beal_klein_initial_check (n,p,k,mask,left,right)`,
  ASM_SIMP_TAC[beal_klein_initial_check; beal_klein_initial_local_dok]);;

let BEAL_KLEIN_INITIAL_LOCAL_NONZERO = prove
 (`!n r (x:int). (x == &r) (mod &n) /\ 0 < r /\ r < n
                 ==> ~(&n divides x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&n:int) divides &r` MP_TAC THENL
   [POP_ASSUM MP_TAC THEN UNDISCH_TAC `(x:int == &r) (mod &n)` THEN
    CONV_TAC INTEGER_RULE;
    ASM_SMT_TAC[num_divides; DIVIDES_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2. The forms q, h, g3 and the adjugate of M at a vector as explicit  *)
(* expressions with shared parts.                                            *)
(* ------------------------------------------------------------------------- *)

let beal_kil_fail s = failwith ("beal_klein_initial_local: " ^ s);;

let beal_kil_int_ty = `:int`;;
let beal_kil_ivar s = mk_var(s,beal_kil_int_ty);;
let beal_kil_tuple (tms:term list) = end_itlist (curry mk_pair) tms;;

let beal_kil_symm l =
  match l with
    [a;b;c;d;e;f] ->
      mk_pair(beal_kil_tuple [a;b;c],
              mk_pair(beal_kil_tuple [b;d;e],beal_kil_tuple [c;e;f]))
  | _ -> beal_kil_fail "symm";;

let beal_kil_pick l is = map (fun i -> el (i - 1) l) is;;

let beal_kil_ivars (s:string) (n:int) =
  map (fun i -> beal_kil_ivar (s ^ string_of_int i)) (1--n);;

let beal_kil_cvars = beal_kil_ivars "c" 15;;
let beal_kil_cc = beal_kil_tuple beal_kil_cvars;;
let beal_kil_vx = `x:int` and beal_kil_vy = `y:int`
and beal_kil_vz = `z:int`;;
let beal_kil_vv = `(x:int,y:int,z:int)`;;

(* (x * a + y * b) + z * c *)

let beal_kil_lin =
  let pat = `(x * A + y * B) + z * C:int`
  and va = `A:int` and vb = `B:int` and vc = `C:int` in
  fun (a,b,c) -> vsubst [a,va; b,vb; c,vc] pat;;

let beal_kil_taus =
  let c i = el (i - 1) beal_kil_cvars in
  let two tm = mk_binop `int_mul` `&2:int` tm in
  map beal_kil_lin
   [two (c 1),c 2,c 3; c 2,c 4,c 5; c 3,c 5,c 6; c 4,c 7,c 8;
    c 5,c 8,c 9; c 6,c 9,c 10; c 7,two (c 11),c 12; c 8,c 12,c 13;
    c 9,c 13,c 14; c 10,c 14,two (c 15)];;

let BEAL_KLEIN_INITIAL_LOCAL_EXACT_PARTIALS =
  let mk c is =
    prove(mk_eq(list_mk_comb(c,[beal_kil_cc; beal_kil_vv]),
                beal_kil_symm (beal_kil_pick beal_kil_taus is)),
          REWRITE_TAC[beal_klein_iform_partial_x; beal_klein_iform_partial_y;
                      beal_klein_iform_partial_z; beal_klein_imat_ofsymm;
                      beal_klein_ivec_dot; PAIR_EQ] THEN
          CONV_TAC INT_RING) in
  [mk `beal_klein_iform_partial_x` [1;2;3;4;5;6];
   mk `beal_klein_iform_partial_y` [2;4;5;7;8;9];
   mk `beal_klein_iform_partial_z` [3;5;6;8;9;10]];;

let beal_kil_tvars = beal_kil_ivars "t" 10
and beal_kil_mvars = beal_kil_ivars "m" 6
and beal_kil_avars = beal_kil_ivars "a" 6
and beal_kil_pvars = beal_kil_ivars "p" 6
and beal_kil_evars = beal_kil_ivars "e" 3;;

let BEAL_KLEIN_INITIAL_LOCAL_EXACT_BIGM =
  let t i = el (i - 1) beal_kil_tvars in
  let px = beal_kil_symm (beal_kil_pick beal_kil_tvars [1;2;3;4;5;6])
  and py = beal_kil_symm (beal_kil_pick beal_kil_tvars [2;4;5;7;8;9])
  and pz = beal_kil_symm (beal_kil_pick beal_kil_tvars [3;5;6;8;9;10]) in
  let lhs = vsubst [px,`px:beal_klein_imat`; py,`py:beal_klein_imat`;
                    pz,`pz:beal_klein_imat`]
     `beal_klein_imat_add
        (beal_klein_imat_add (beal_klein_imat_scale x px)
                             (beal_klein_imat_scale y py))
        (beal_klein_imat_scale z pz)`
  and rhs = beal_kil_symm (map beal_kil_lin
     [t 1,t 2,t 3; t 2,t 4,t 5; t 3,t 5,t 6; t 4,t 7,t 8; t 5,t 8,t 9;
      t 6,t 9,t 10]) in
  prove(mk_eq(lhs,rhs),
        REWRITE_TAC[beal_klein_imat_add; beal_klein_imat_scale;
                    beal_klein_ivec_add; beal_klein_ivec_scale]);;

let beal_kil_mm = beal_kil_symm beal_kil_mvars;;
let beal_kil_aa = beal_kil_symm beal_kil_avars;;

let BEAL_KLEIN_INITIAL_LOCAL_EXACT_ADJ = prove
 (mk_eq(mk_comb(`beal_klein_imat_adj`,beal_kil_mm),
        beal_kil_symm
         [`m4 * m6 - m5 * m5:int`; `m3 * m5 - m2 * m6:int`;
          `m2 * m5 - m3 * m4:int`; `m1 * m6 - m3 * m3:int`;
          `m2 * m3 - m1 * m5:int`; `m1 * m4 - m2 * m2:int`]),
  REWRITE_TAC(BEAL_KLEIN_IMAT_DEFS @ BEAL_KLEIN_IVEC_DEFS) THEN
  REWRITE_TAC[PAIR_EQ] THEN CONV_TAC INT_RING);;

let BEAL_KLEIN_INITIAL_LOCAL_EXACT_DET = prove
 (mk_eq(mk_comb(`beal_klein_imat_det`,beal_kil_mm),
        `(m1 * (m4 * m6 - m5 * m5) + m2 * (m3 * m5 - m2 * m6)) +
         m3 * (m2 * m5 - m3 * m4):int`),
  REWRITE_TAC(BEAL_KLEIN_IMAT_DEFS @ BEAL_KLEIN_IVEC_DEFS) THEN
  CONV_TAC INT_RING);;

let BEAL_KLEIN_INITIAL_LOCAL_EXACT_G = prove
 (mk_eq(mk_comb(`int_neg`,
          list_mk_comb(`beal_klein_imat_dot`,
           [mk_comb(`beal_klein_imat_transpose`,beal_kil_aa);
            beal_kil_symm beal_kil_pvars])),
        `--(((a1 * p1 + a4 * p4) + a6 * p6) +
            &2 * ((a2 * p2 + a3 * p3) + a5 * p5)):int`),
  REWRITE_TAC(BEAL_KLEIN_IMAT_DEFS @ BEAL_KLEIN_IVEC_DEFS) THEN
  CONV_TAC INT_RING);;

let BEAL_KLEIN_INITIAL_LOCAL_EXACT_Q = prove
 (mk_eq(list_mk_comb(`beal_klein_iform_q`,[beal_kil_cc; beal_kil_vv]),
   `(((c1 * x + ((&2 * c2) * y + (&2 * c3) * z)) * x +
      (((&3 * c4) * y + (&6 * c5) * z) * y + (&3 * c6) * (z * z))) * x +
     ((((&2 * c7) * y + (&6 * c8) * z) * y + (&6 * c9) * (z * z)) * y +
      (&2 * c10) * (z * (z * z)))) * x +
    ((((c11 * y + (&2 * c12) * z) * y + (&3 * c13) * (z * z)) * y +
      (&2 * c14) * (z * (z * z))) * y +
     c15 * (z * (z * (z * z)))):int`),
  REWRITE_TAC[beal_klein_iform_q] THEN CONV_TAC INT_RING);;

let BEAL_KLEIN_INITIAL_LOCAL_EXACT_THAT = prove
 (mk_eq(list_mk_comb(`beal_klein_ivec_dot`,
         [beal_kil_tuple beal_kil_evars;
          list_mk_comb(`beal_klein_imat_mulvec`,
            [beal_kil_aa; beal_kil_tuple beal_kil_evars])]),
   `(e1 * ((a1 * e1 + a2 * e2) + a3 * e3) +
     e2 * ((a2 * e1 + a4 * e2) + a5 * e3)) +
    e3 * ((a3 * e1 + a5 * e2) + a6 * e3):int`),
  REWRITE_TAC(BEAL_KLEIN_IMAT_DEFS @ BEAL_KLEIN_IVEC_DEFS) THEN
  CONV_TAC INT_RING);;

(* The forms at the tensor (c1,...,c15) and the vector (x,y,z).              *)

let BEAL_KLEIN_INITIAL_LOCAL_FORM_BIGM =
  (PURE_REWRITE_CONV[beal_klein_iform_bigm; beal_klein_iform_pair] THENC
   PURE_REWRITE_CONV BEAL_KLEIN_INITIAL_LOCAL_EXACT_PARTIALS THENC
   PURE_REWRITE_CONV[BEAL_KLEIN_INITIAL_LOCAL_EXACT_BIGM])
  (list_mk_comb(`beal_klein_iform_bigm`,[beal_kil_cc; beal_kil_vv]));;

let BEAL_KLEIN_INITIAL_LOCAL_FORM_ADJ =
  (PURE_REWRITE_CONV[BEAL_KLEIN_INITIAL_LOCAL_FORM_BIGM] THENC
   PURE_REWRITE_CONV[BEAL_KLEIN_INITIAL_LOCAL_EXACT_ADJ])
  (mk_comb(`beal_klein_imat_adj`,
     list_mk_comb(`beal_klein_iform_bigm`,[beal_kil_cc; beal_kil_vv])));;

let BEAL_KLEIN_INITIAL_LOCAL_FORM_H =
  (PURE_REWRITE_CONV[beal_klein_iform_h] THENC
   PURE_REWRITE_CONV[BEAL_KLEIN_INITIAL_LOCAL_FORM_BIGM] THENC
   PURE_REWRITE_CONV[BEAL_KLEIN_INITIAL_LOCAL_EXACT_DET])
  (list_mk_comb(`beal_klein_iform_h`,[beal_kil_cc; beal_kil_vv]));;

let BEAL_KLEIN_INITIAL_LOCAL_FORM_G3 =
  (PURE_REWRITE_CONV[beal_klein_iform_g3] THENC
   PURE_REWRITE_CONV(BEAL_KLEIN_INITIAL_LOCAL_FORM_ADJ ::
                     BEAL_KLEIN_INITIAL_LOCAL_EXACT_PARTIALS) THENC
   PURE_REWRITE_CONV[BEAL_KLEIN_INITIAL_LOCAL_EXACT_G])
  (list_mk_comb(`beal_klein_iform_g3`,[beal_kil_cc; beal_kil_vv]));;

(* ------------------------------------------------------------------------- *)
(* Part 3. Rules for the programs and the labels.                            *)
(* ------------------------------------------------------------------------- *)

(* a tuple congruent to a tuple, from the entries *)

let BEAL_KLEIN_INITIAL_LOCAL_VEC_INTRO = prove
 (`!n X (p1:int) (p2:int) (p3:int) (q1:int) (q2:int) (q3:int).
        X = (p1,p2,p3)
        ==> (p1 == q1) (mod n) ==> (p2 == q2) (mod n) ==> (p3 == q3) (mod n)
        ==> beal_klein_ivec_modeq n X (q1,q2,q3)`,
  ASM_SIMP_TAC[beal_klein_ivec_modeq]);;

let BEAL_KLEIN_INITIAL_LOCAL_MAT_INTRO = prove
 (`!n X (p1:int) (p2:int) (p3:int) (p4:int) (p5:int) (p6:int) (p7:int)
     (p8:int) (p9:int) (q1:int) (q2:int) (q3:int) (q4:int) (q5:int) (q6:int)
     (q7:int) (q8:int) (q9:int).
        X = ((p1,p2,p3),(p4,p5,p6),(p7,p8,p9))
        ==> (p1 == q1) (mod n) ==> (p2 == q2) (mod n) ==> (p3 == q3) (mod n)
        ==> (p4 == q4) (mod n) ==> (p5 == q5) (mod n) ==> (p6 == q6) (mod n)
        ==> (p7 == q7) (mod n) ==> (p8 == q8) (mod n) ==> (p9 == q9) (mod n)
        ==> beal_klein_imat_modeq n X ((q1,q2,q3),(q4,q5,q6),(q7,q8,q9))`,
  ASM_SIMP_TAC[beal_klein_imat_modeq; beal_klein_ivec_modeq]);;

let BEAL_KLEIN_INITIAL_LOCAL_FORM_INTRO = prove
 (`!n X (p1:int) (p2:int) (p3:int) (p4:int) (p5:int) (p6:int) (p7:int)
     (p8:int) (p9:int) (p10:int) (p11:int) (p12:int) (p13:int) (p14:int)
     (p15:int) (q1:int) (q2:int) (q3:int) (q4:int) (q5:int) (q6:int) (q7:int)
     (q8:int) (q9:int) (q10:int) (q11:int) (q12:int) (q13:int) (q14:int)
     (q15:int).
        X = (p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15)
        ==> (p1 == q1) (mod n) ==> (p2 == q2) (mod n) ==> (p3 == q3) (mod n)
        ==> (p4 == q4) (mod n) ==> (p5 == q5) (mod n) ==> (p6 == q6) (mod n)
        ==> (p7 == q7) (mod n) ==> (p8 == q8) (mod n) ==> (p9 == q9) (mod n)
        ==> (p10 == q10) (mod n) ==> (p11 == q11) (mod n)
        ==> (p12 == q12) (mod n) ==> (p13 == q13) (mod n)
        ==> (p14 == q14) (mod n) ==> (p15 == q15) (mod n)
        ==> beal_klein_iform_modeq n X
             (q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15)`,
  ASM_SIMP_TAC[beal_klein_iform_modeq]);;

(* the rules of the arithmetic of residues *)

let BEAL_KLEIN_INITIAL_LOCAL_CONG_RULES = prove
 (`(!n x:int. (x == x) (mod n)) /\
   (!n x y z:int.
        (x == y) (mod n) ==> (y == z) (mod n) ==> (x == z) (mod n)) /\
   (!n x a y b:int.
        (x == a) (mod n) ==> (y == b) (mod n) ==> (x + y == a + b) (mod n)) /\
   (!n x a y b:int.
        (x == a) (mod n) ==> (y == b) (mod n) ==> (x - y == a - b) (mod n)) /\
   (!n x a y b:int.
        (x == a) (mod n) ==> (y == b) (mod n) ==> (x * y == a * b) (mod n)) /\
   (!n x a:int. (x == a) (mod n) ==> (--x == --a) (mod n)) /\
   (!n x a k. (x == a) (mod n) ==> (x pow k == a pow k) (mod n)) /\
   (!n x c:int. x rem n = c ==> (x == c) (mod n)) /\
   (!n x y z:int. x = y ==> (y == z) (mod n) ==> (x == z) (mod n))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [CONV_TAC INTEGER_RULE; CONV_TAC INTEGER_RULE; CONV_TAC INTEGER_RULE;
    CONV_TAC INTEGER_RULE; CONV_TAC INTEGER_RULE; CONV_TAC INTEGER_RULE;
    REWRITE_TAC[INT_CONG_POW];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_CONG_RREM; INT_CONG_REFL];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let BEAL_KLEIN_INITIAL_LOCAL_CONG_SYM_RULE = prove
 (`(x:int == y) (mod n) ==> (y == x) (mod n)`,
  CONV_TAC INTEGER_RULE);;

(* the box from the three ranges *)

let BEAL_KLEIN_INITIAL_LOCAL_BOX_OF_RANGE = prove
 (`!n (R:beal_klein_ivec->bool).
        (!x. &0 <= x /\ x < &n
             ==> !y. &0 <= y /\ y < &n
                     ==> !z. &0 <= z /\ z < &n ==> R (x,y,z))
        ==> !v. beal_klein_initial_inbox n v ==> R v`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_initial_inbox] THEN MESON_TAC[]);;

(* the initial tensor and the error of a label *)

let BEAL_KLEIN_INITIAL_LOCAL_TENSOR_UNFOLD = prove
 (`!n (h:int) (t:int) (j:int).
        beal_klein_initial_tensor n (h,t,j) =
        beal_klein_iinvdata_mainform (&0,h,t,j)
          (((h pow 3) pow 11) rem &n)
          (((&1 - (h pow 3) pow 11 * h pow 3) * j pow 11) rem &n)`,
  REWRITE_TAC[beal_klein_initial_tensor; beal_klein_initial_start;
              beal_klein_initial_a0; beal_klein_initial_b0]);;

let BEAL_KLEIN_INITIAL_LOCAL_ERROR_UNFOLD = prove
 (`!n (h:int) (t:int) (j:int).
        &n divides beal_klein_initial_error (h,t,j) <=>
        (&1 - ((h pow 3) pow 11 * h pow 3 +
               ((&1 - (h pow 3) pow 11 * h pow 3) * j pow 11) * j)) rem &n =
        &0`,
  REWRITE_TAC[INT_REM_EQ_0; beal_klein_initial_error; beal_klein_initial_a0;
              beal_klein_initial_b0]);;

let rec beal_kil_tuple_conv (conv:conv) (tm:term) : thm =
  if is_pair tm then
    COMB2_CONV (RAND_CONV conv) (beal_kil_tuple_conv conv) tm
  else conv tm;;

(* the initial tensor as 15 polynomials in h, t, j and the two coefficients *)

let BEAL_KLEIN_INITIAL_LOCAL_MAINFORM_POLY =
  (REWRITE_CONV BEAL_KLEIN_IINVDATA_DEFS THENC
   beal_kil_tuple_conv INT_POLY_CONV)
  `beal_klein_iinvdata_mainform (&0,h,t,j) r s`;;

(* the flagged indices as a list *)

let BEAL_KLEIN_INITIAL_LOCAL_FLAGGED_MAP = prove
 (`!n k xs i. beal_klein_initial_flagged n k xs i <=>
              MEM i (MAP (\(q,h,t,j). beal_klein_initial_index n k q h t)
                         xs)`,
  REWRITE_TAC[beal_klein_initial_flagged; MEM_MAP; EXISTS_PAIR_THM] THEN
  MESON_TAC[]);;
