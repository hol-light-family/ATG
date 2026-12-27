(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,5): the finite verification, parts C2   *)
(* and C3: the shears. Every integral form that satisfies the conditions of  *)
(* an obstruction other than the last one is in an explicit list of 283      *)
(* forms.                                                                    *)
(*                                                                           *)
(* COMPUTATION, proved here by inference.                                    *)
(*                                                                           *)
(* BEAL_EDWARDS_SEARCH_FORMS_NONZERO (C2): if (z,y,x) is in                  *)
(* beal_edwards_search_squares and beal_edwards_candidate v x y z, then v is *)
(* in beal_edwards_search_forms.                                             *)
(* BEAL_EDWARDS_SEARCH_FORMS_ZERO (C3): if beal_edwards_candidate v x y (&0) *)
(* then v is in beal_edwards_search_forms.                                   *)
(*                                                                           *)
(* How the conditions determine v = (a0,...,a12), and the proof.             *)
(* C2, z nonzero (152 triples). The equation scale v z = shear (chartz x y   *)
(* z) a1 says z^i a_i = w_i for the thirteen slots w_i of the sheared chart  *)
(* (BEAL_EDWARDS_SEARCH_SHEAR_NZ_GEN), so v is determined by x, y, z and a1  *)
(* and exists only if z^i divides w_i for all i. For a triple the chart is   *)
(* evaluated once. The slot a1 is bounded by 2 |a1| <= 600 + |z| or by       *)
(* |a2| <= |a1| + 2 |z| with y = z a2 - a1^2, whichever is sharper           *)
(* (BEAL_EDWARDS_SEARCH_SHEAR_NZ_RANGE1, 2); z divides y + a1^2, which       *)
(* excludes whole residue classes of a1 modulo the prime powers of z (a      *)
(* tree of classes: 3,694 classes, 3,088 of them dead); the 4,374 values of  *)
(* a1 that remain are settled one by one: the first slot i with z^i not      *)
(* dividing w_i is evaluated (4,086 values: slot 3 in 2,908 cases, slot 4 in *)
(* 609, slots 5 to 11 in 569), or all slots are evaluated and divided: then  *)
(* either the bound on a2 fails (33 values) or v is one of the 255 forms of  *)
(* the list with a0 nonzero.                                                 *)
(* C3, z = 0. Then y = -a1^2, x = a1^3, 0 < a1 <= 300, |a2| <= a1,           *)
(* 4 a1 a3 = 3 a2^2 (BEAL_EDWARDS_SEARCH_SHEAR_ZC_CAND), and the second      *)
(* equation of candidate says (2 y)^i a_i = w_i for w = shear (scale (charty *)
(* x y 0) 2) (-(a1 a2)) (BEAL_EDWARDS_SEARCH_SHEAR_ZC_GEN; only three slots  *)
(* of the scaled chart are nonzero). For each b = a1 the values of a2 are    *)
(* sieved by 4 b dividing 3 a2^2 (classes modulo the prime powers of 4 b; a  *)
(* prime p >= 11 of 4 b must divide a2, BEAL_EDWARDS_SEARCH_SHEAR_ZC_PRIME:  *)
(* 2,368 classes), and the 1,386 values that remain are settled one by one   *)
(* as before (slot 3 in 284 cases, 4 in 574, 5 in 176, 6 to 9 in 50, 11 in   *)
(* 274); 28 give the forms of the list with a0 = 0.                          *)
(* The cheapest slot that fails is used, and classes instead of single       *)
(* values where possible (the counts in the header of                        *)
(* Beal/beal_edwards_search.ml are for single values and the slots 11 and    *)
(* 12).                                                                      *)
(* Operands: up to 129 bits (C2) and 219 bits (C3). Time: about 19 seconds   *)
(* (C2 13 s, C3 5 s).                                                        *)
(*                                                                           *)
(* Needs: Beal/beal_edwards_spec.ml (beal_edwards_candidate),                *)
(* Beal/beal_edwards_search.ml (lists), Beal/pbeal_search_lemmas.ml          *)
(* (chains).                                                                 *)
(* Used in Beal/beal_edwards_sound.ml (BEAL_EDWARDS_SEARCH_FORMS).           *)
(* The other constants and theorems of the file are                          *)
(* beal_edwards_search_shear_..., BEAL_EDWARDS_SEARCH_SHEAR_...; the OCaml   *)
(* functions are in the module Beal_edwards_search_shear and in              *)
(* beal_edwards_search_shear_nz_triple, beal_edwards_search_shear_zc_row.    *)
(* Priority: num (the variables are integers and are annotated).             *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_search_lemmas.ml";;
needs "Beal/beal_edwards_form.ml";;
needs "Beal/beal_edwards_spec.ml";;
needs "Beal/beal_edwards_search.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Classes of an integer variable in a range, and their members.             *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_search_shear_cls = new_definition
 `beal_edwards_search_shear_cls (P:int->bool) (B:num) (M:num) (c:num) <=>
    !a:int. a rem &M = &c ==> abs a < &B ==> P a`;;

let beal_edwards_search_shear_clsj = new_definition
 `beal_edwards_search_shear_clsj (P:int->bool) (B:num) (M:num) (p:num)
                                (c:num) (t:num) <=>
    beal_edwards_search_shear_cls P B (M * p) (c + t * M)`;;

let beal_edwards_search_shear_memj = new_definition
 `beal_edwards_search_shear_memj (P:int->bool) (M:num) (c:num) (L:num)
                                (j:num) <=>
    P (&c + &M * &j - &M * &L:int)`;;

let BEAL_EDWARDS_SEARCH_SHEAR_SPLIT = prove
 (`!(P:int->bool) B M p c.
        ~(p = 0)
        ==> pbeal_sv_upto (beal_edwards_search_shear_clsj P B M p c) p
        ==> beal_edwards_search_shear_cls P B M c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[pbeal_sv_upto; beal_edwards_search_shear_clsj;
              beal_edwards_search_shear_cls] THEN
  DISCH_TAC THEN X_GEN_TAC `a:int` THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?t. t < p /\ (a div &M) rem &p = &t`
   (X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC)
  THENL
   [MP_TAC(SPECL [`a div &M`; `&p:int`] INT_DIVISION) THEN
    ASM_SMT_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  ASM_SMT_TAC[INT_OF_NUM_MUL; INT_REM_MUL_REM]);;

let BEAL_EDWARDS_SEARCH_SHEAR_CLSJ = prove
 (`!(P:int->bool) B M p c t M' u c'.
        M * p = M' ==> t * M = u ==> c + u = c'
        ==> beal_edwards_search_shear_cls P B M' c'
        ==> beal_edwards_search_shear_clsj P B M p c t`,
  ASM_SMT_TAC[beal_edwards_search_shear_clsj]);;

let BEAL_EDWARDS_SEARCH_SHEAR_MEMB_ARITH = prove
 (`!M c L n B d a:int.
        &0 < M /\ c + B <= M * (L + &1) /\ B + M * L <= c + M * n /\
        d * M + c = a /\ abs a < B
        ==> &0 <= d + L /\ d + L < n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`M:int`; `d:int`; `--(L + &1):int`] INT_LE_LMUL) THEN
    ASM_SMT_TAC[];
    REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`M:int`; `n - L:int`; `d:int`] INT_LE_LMUL) THEN
    ASM_SMT_TAC[]]);;

let BEAL_EDWARDS_SEARCH_SHEAR_MEMB = prove
 (`!(P:int->bool) B M c L n.
        ~(M = 0) ==> c + B <= M * (L + 1) ==> B + M * L <= c + M * n
        ==> pbeal_sv_upto (beal_edwards_search_shear_memj P M c L) n
        ==> beal_edwards_search_shear_cls P B M c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[pbeal_sv_upto; beal_edwards_search_shear_memj;
              beal_edwards_search_shear_cls] THEN
  DISCH_TAC THEN X_GEN_TAC `a:int` THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&M:int`; `&c:int`; `&L:int`; `&n:int`; `&B:int`;
                `a div &M`; `a:int`] BEAL_EDWARDS_SEARCH_SHEAR_MEMB_ARITH) THEN
  ASM_SMT_TAC[INT_OF_NUM_OF_INT]);;

let BEAL_EDWARDS_SEARCH_SHEAR_MEMJ = prove
 (`!(P:int->bool) M c L j v.
        &c + &M * &j - &M * &L:int = v ==> P v
        ==> beal_edwards_search_shear_memj P M c L j`,
  ASM_SIMP_TAC[beal_edwards_search_shear_memj]);;

let BEAL_EDWARDS_SEARCH_SHEAR_ROOT = prove
 (`!(P:int->bool) B.
        beal_edwards_search_shear_cls P B 1 0
        ==> (!a. ~(abs a < &B) ==> P a)
        ==> !a. P a`,
  REWRITE_TAC[beal_edwards_search_shear_cls; INT_REM_1] THEN MESON_TAC[]);;

(* The quantity u + w * a^2 modulo q on a class: it is constant when q       *)
(* divides (c + c) * M and M * M.                                            *)

let BEAL_EDWARDS_SEARCH_SHEAR_SQUARE = prove
 (`!q M c u w r (a:int) D k.
        &q * k = D ==> (&q:int) divides (&c + &c) * &M
        ==> (&q:int) divides &M * &M
        ==> (u + w * &c pow 2) rem &q = &r ==> ~(r = 0)
        ==> a rem &M = &c ==> ~(D divides u + w * a pow 2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&q:int) divides u + w * &c pow 2` MP_TAC THENL
   [MP_TAC(SPECL [`a:int`; `&M:int`] INT_DIVISION_SIMP) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&q * k divides u + w * (a:int) pow 2` THEN
    UNDISCH_TAC `(&q:int) divides &M * &M` THEN
    UNDISCH_TAC `(&q:int) divides (&c + &c) * &M` THEN
    REWRITE_TAC[INT_POW_2] THEN
    SPEC_TAC(`a div &M`,`d:int`) THEN SPEC_TAC(`&M:int`,`m:int`) THEN
    SPEC_TAC(`&c:int`,`e:int`) THEN SPEC_TAC(`&q:int`,`n:int`) THEN
    CONV_TAC INTEGER_RULE;
    ASM_REWRITE_TAC[GSYM INT_REM_EQ_0; INT_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* A slot equation d * a = w with numerals d and w.                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SHEAR_DIVIDES = prove
 (`!d k c:int. d * k = c ==> d divides c`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC INTEGER_RULE);;

let BEAL_EDWARDS_SEARCH_SHEAR_NODIV = prove
 (`!(d:int) a w r. d * a = w ==> w rem d = &r ==> ~(r = 0) ==> F`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(d * a) rem d = &0` SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ_0] THEN CONV_TAC INTEGER_RULE;
    REWRITE_TAC[INT_OF_NUM_EQ] THEN MESON_TAC[]]);;

let BEAL_EDWARDS_SEARCH_SHEAR_CANCEL = prove
 (`!(d:int) a f w. d * a = w ==> d * f = w ==> ~(d = &0) ==> a = f`,
  ASM_SMT_TAC[INT_EQ_MUL_LCANCEL]);;

(* ------------------------------------------------------------------------- *)
(* The case z nonzero (C2). For fixed invariants x, y, z the forms are       *)
(* sorted by their slot 1.                                                   *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_search_shear_nz = new_definition
 `beal_edwards_search_shear_nz (x:int) (y:int) (z:int) (a1:int) <=>
    !(a0:int) (a2:int) (a3:int) (a4:int) (a5:int) (a6:int) (a7:int)
     (a8:int) (a9:int) (a10:int) (a11:int) (a12:int).
        beal_edwards_candidate
          (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12) x y z
        ==> MEM (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12)
                beal_edwards_search_forms`;;

let BEAL_EDWARDS_SEARCH_SHEAR_NZ_ALL = prove
 (`!x y z. (!a. beal_edwards_search_shear_nz x y z a)
           ==> !v. beal_edwards_candidate v x y z
                   ==> MEM v beal_edwards_search_forms`,
  ASM_SIMP_TAC[beal_edwards_search_shear_nz; FORALL_PAIR_THM]);;

(* The conditions used: the bounds, the Hessian condition, and the thirteen  *)
(* equations of the chart Z, with the chart given by its slots.              *)

let BEAL_EDWARDS_SEARCH_SHEAR_NZ_GEN =
  let vt = `(a0:int,a1:int,a2:int,a3:int,a4:int,a5:int,a6:int,a7:int,a8:int,
             a9:int,a10:int,a11:int,a12:int)`
  and ct = `(c0:int,c1:int,c2:int,c3:int,c4:int,c5:int,c6:int,c7:int,c8:int,
             c9:int,c10:int,c11:int,c12:int)` in
  let lhs = rand(concl(REWRITE_CONV[beal_edwards_scale_int]
              (list_mk_comb(`beal_edwards_scale_int`,[vt; `z:int`]))))
  and rhs = rand(concl(REWRITE_CONV[beal_edwards_shear_int]
              (list_mk_comb(`beal_edwards_shear_int`,[ct; `a1:int`])))) in
  let eqs = list_mk_conj (map2 (curry mk_eq) (striplist dest_pair lhs)
                                              (striplist dest_pair rhs)) in
  let cand = list_mk_comb(`beal_edwards_candidate`,
                          [vt; `x:int`; `y:int`; `z:int`])
  and chart = mk_eq(`beal_edwards_chartz_int x y z`,ct) in
  let concl = mk_conj(`abs(a2:int) <= abs a1 + &2 * abs(z:int)`,eqs) in
  prove
   (list_mk_forall(striplist dest_pair vt @ [`x:int`; `y:int`; `z:int`] @
                   striplist dest_pair ct,
                   mk_imp(cand,mk_imp(chart,concl))),
    REPEAT GEN_TAC THEN REWRITE_TAC[beal_edwards_candidate] THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN
      REWRITE_TAC[el 6 (CONJUNCTS th)] THEN MP_TAC(el 10 (CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[beal_edwards_scale_int; beal_edwards_shear_int;
                    PAIR_EQ]);;

let BEAL_EDWARDS_SEARCH_SHEAR_CAND = prove
 (`!(a0:int) (a1:int) (a2:int) (a3:int) (a4:int) (a5:int) (a6:int)
    (a7:int) (a8:int) (a9:int) (a10:int) (a11:int) (a12:int) x y z.
        beal_edwards_candidate
          (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12) x y z
        ==> &2 * abs a1 <= &600 + abs z /\
            abs a2 <= abs a1 + &2 * abs z /\
            y = z * a2 - a1 pow 2`,
  ASM_SMT_TAC[beal_edwards_candidate]);;

(* Outside the range the slot 1 is impossible.                               *)

let BEAL_EDWARDS_SEARCH_SHEAR_NZ_RANGE1 = prove
 (`!x y z B. &600 + abs z < &2 * &B
             ==> !a. ~(abs a < &B) ==> beal_edwards_search_shear_nz x y z a`,
  ASM_SMT_TAC[beal_edwards_search_shear_nz; BEAL_EDWARDS_SEARCH_SHEAR_CAND]);;

let BEAL_EDWARDS_SEARCH_SHEAR_NZ_RANGE2 = prove
 (`!x y z B. abs z <= &B /\ &2 * z pow 2 + abs y < &B * (&B - abs z)
             ==> !a. ~(abs a < &B) ==> beal_edwards_search_shear_nz x y z a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `a:int` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_edwards_search_shear_nz] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP BEAL_EDWARDS_SEARCH_SHEAR_CAND) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`&B:int`; `abs(a:int)`; `&B - abs(z:int)`;
                `abs(a:int) - abs(z:int)`] INT_LE_MUL2) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(a:int) * (abs a - abs z) <= &2 * z pow 2 + abs(y:int)`
  MP_TAC THENL [ALL_TAC; ASM_INT_ARITH_TAC] THEN
  SUBGOAL_THEN `(a:int) pow 2 = z * a2 - y` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_SUB_LDISTRIB; GSYM INT_POW_2; INT_POW2_ABS] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`abs(z:int)`; `abs(a2:int)`; `abs(a:int) + &2 * abs(z:int)`]
    INT_LE_LMUL) THEN
  ASM_SMT_TAC[INT_ABS_MUL]);;

(* A class of slots 1 that the Hessian condition excludes modulo q.          *)

let BEAL_EDWARDS_SEARCH_SHEAR_NZ_KILL = prove
 (`!x y z q k M c r B.
        &q * k = z ==> (&q:int) divides (&c + &c) * &M
        ==> (&q:int) divides &M * &M
        ==> (y + &1 * &c pow 2) rem &q = &r ==> ~(r = 0)
        ==> beal_edwards_search_shear_cls
              (beal_edwards_search_shear_nz x y z) B M c`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[beal_edwards_search_shear_cls;
              beal_edwards_search_shear_nz] THEN
  X_GEN_TAC `a:int` THEN DISCH_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP BEAL_EDWARDS_SEARCH_SHEAR_CAND) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `M:num`; `c:num`; `y:int`; `&1:int`; `r:num`;
                `a:int`; `z:int`; `k:int`]
    BEAL_EDWARDS_SEARCH_SHEAR_SQUARE) THEN
  ASM_SMT_TAC[int_divides]);;

let BEAL_EDWARDS_SEARCH_SHEAR_NZ_KILL1 = prove
 (`!x y z q k M k' c r B.
        &q * k = z ==> q * k' = M
        ==> (y + &1 * &c pow 2) rem &q = &r ==> ~(r = 0)
        ==> beal_edwards_search_shear_cls
              (beal_edwards_search_shear_nz x y z) B M c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(&q:int) divides (&c + &c) * &(q * k') /\
    (&q:int) divides &(q * k') * &(q * k')`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    CONJ_TAC THEN SPEC_TAC(`&q:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
    ASM_SMT_TAC[BEAL_EDWARDS_SEARCH_SHEAR_NZ_KILL]]);;

(* ------------------------------------------------------------------------- *)
(* The case z = 0 (C3). The forms are sorted by their slots 1 and 2.         *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_search_shear_zc = new_definition
 `beal_edwards_search_shear_zc (b:int) (c:int) <=>
    !(a0:int) (a3:int) (a4:int) (a5:int) (a6:int) (a7:int) (a8:int)
     (a9:int) (a10:int) (a11:int) (a12:int) (x:int) (y:int).
        beal_edwards_candidate
          (a0,b,c,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12) x y (&0)
        ==> MEM (a0,b,c,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12)
                beal_edwards_search_forms`;;

let beal_edwards_search_shear_zrow = new_definition
 `beal_edwards_search_shear_zrow (b:num) <=>
    !c. beal_edwards_search_shear_zc (&b) c`;;

let BEAL_EDWARDS_SEARCH_SHEAR_CUBE_POS = prove
 (`!a:int. &0 <= a pow 3 ==> &0 <= a`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[INT_NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`3`; `--a:int`] INT_POW_LE_1) THEN
  ASM_SMT_TAC[]);;

(* What the conditions say when z = 0.                                       *)

let BEAL_EDWARDS_SEARCH_SHEAR_ZC_CAND = prove
 (`!(a0:int) (a1:int) (a2:int) (a3:int) (a4:int) (a5:int) (a6:int)
    (a7:int) (a8:int) (a9:int) (a10:int) (a11:int) (a12:int) x y.
        beal_edwards_candidate
          (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12) x y (&0)
        ==> &0 < a1 /\ a1 <= &300 /\ abs a2 <= a1 /\
            &4 * a1 * a3 = &3 * a2 pow 2 /\
            y = --(a1 pow 2) /\ x = a1 pow 3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_edwards_candidate; INT_MUL_LZERO;
    INT_SUB_LZERO; INT_ABS_NUM; INT_MUL_RZERO; INT_ADD_RID] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [0; 2; 5; 6; 7; 8; 9]) THEN
  ASM_SMT_TAC[BEAL_EDWARDS_SEARCH_SHEAR_CUBE_POS]);;

(* The thirteen equations of the chart Y when z = 0, with the chart given by *)
(* its slots and the shear parameter s.                                      *)

let BEAL_EDWARDS_SEARCH_SHEAR_ZC_GEN =
  let vt = `(a0:int,a1:int,a2:int,a3:int,a4:int,a5:int,a6:int,a7:int,a8:int,
             a9:int,a10:int,a11:int,a12:int)`
  and et = `(e0:int,e1:int,e2:int,e3:int,e4:int,e5:int,e6:int,e7:int,e8:int,
             e9:int,e10:int,e11:int,e12:int)` in
  let lhs = rand(concl(REWRITE_CONV[beal_edwards_scale_int]
              (list_mk_comb(`beal_edwards_scale_int`,
                            [vt; `&2 * --((a1:int) pow 2)`]))))
  and rhs = rand(concl(REWRITE_CONV[beal_edwards_shear_int]
              (list_mk_comb(`beal_edwards_shear_int`,[et; `s:int`])))) in
  let eqs = list_mk_conj (map2 (curry mk_eq) (striplist dest_pair lhs)
                                              (striplist dest_pair rhs)) in
  let cand = list_mk_comb(`beal_edwards_candidate`,
                          [vt; `x:int`; `y:int`; `&0:int`])
  and chart = mk_eq(`beal_edwards_scale_int
                      (beal_edwards_charty_int ((a1:int) pow 3)
                                               (--((a1:int) pow 2)) (&0))
                      (&2)`,et)
  and seq = `s:int = --(a1 * a2)` in
  prove
   (list_mk_forall(striplist dest_pair vt @ [`x:int`; `y:int`] @
                   striplist dest_pair et @ [`s:int`],
                   mk_imp(cand,mk_imp(chart,mk_imp(seq,eqs)))),
    REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_EDWARDS_SEARCH_SHEAR_ZC_CAND) THEN
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      SUBST_ALL_TAC(el 4 ths) THEN SUBST_ALL_TAC(el 5 ths)) THEN
    FIRST_X_ASSUM(MP_TAC o el 11 o CONJUNCTS o
      GEN_REWRITE_RULE I [beal_edwards_candidate]) THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO; INT_SUB_LZERO; beal_edwards_scale_int;
                    beal_edwards_shear_int; PAIR_EQ]);;

(* The chart Y at z = 0, scaled by 2: only three slots are nonzero.          *)

let BEAL_EDWARDS_SEARCH_SHEAR_ZC_CHART =
  let rec tuple_conv c tm =
    if is_pair tm then COMB2_CONV (RAND_CONV c) (tuple_conv c) tm else c tm in
  GENL [`x:int`; `y:int`]
   ((REWRITE_CONV[beal_edwards_charty_int; beal_edwards_scale_int] THENC
     tuple_conv INT_POLY_CONV)
    `beal_edwards_scale_int (beal_edwards_charty_int x y (&0)) (&2)`);;

let BEAL_EDWARDS_SEARCH_SHEAR_ZC_RANGE = prove
 (`!b B. b < &B
         ==> !c. ~(abs c < &B) ==> beal_edwards_search_shear_zc b c`,
  ASM_SMT_TAC[beal_edwards_search_shear_zc;
    BEAL_EDWARDS_SEARCH_SHEAR_ZC_CAND]);;

let BEAL_EDWARDS_SEARCH_SHEAR_ZC_KILL = prove
 (`!b D q k M c r B.
        &4 * b = D ==> &q * k = D ==> (&q:int) divides (&c + &c) * &M
        ==> (&q:int) divides &M * &M
        ==> (&0 + &3 * &c pow 2) rem &q = &r ==> ~(r = 0)
        ==> beal_edwards_search_shear_cls
              (beal_edwards_search_shear_zc b) B M c`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPLICATE_TAC 5 DISCH_TAC THEN
  REWRITE_TAC[beal_edwards_search_shear_cls;
              beal_edwards_search_shear_zc] THEN
  X_GEN_TAC `a:int` THEN DISCH_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS o
    MATCH_MP BEAL_EDWARDS_SEARCH_SHEAR_ZC_CAND) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`q:num`; `M:num`; `c:num`; `&0:int`; `&3:int`; `r:num`;
                `a:int`; `&4 * b:int`; `k:int`]
    BEAL_EDWARDS_SEARCH_SHEAR_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  REWRITE_TAC[int_divides] THEN ASM_SMT_TAC[]);;

let BEAL_EDWARDS_SEARCH_SHEAR_ZC_KILL1 = prove
 (`!b D q k M k' c r B.
        &4 * b = D ==> &q * k = D ==> q * k' = M
        ==> (&0 + &3 * &c pow 2) rem &q = &r ==> ~(r = 0)
        ==> beal_edwards_search_shear_cls
              (beal_edwards_search_shear_zc b) B M c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(&q:int) divides (&c + &c) * &(q * k') /\
    (&q:int) divides &(q * k') * &(q * k')`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    CONJ_TAC THEN SPEC_TAC(`&q:int`,`n:int`) THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[BEAL_EDWARDS_SEARCH_SHEAR_ZC_KILL]]);;

let BEAL_EDWARDS_SEARCH_SHEAR_ZC_ZERO = prove
 (`beal_edwards_search_shear_zrow 0`,
  ASM_SMT_TAC[beal_edwards_search_shear_zrow; beal_edwards_search_shear_zc;
    BEAL_EDWARDS_SEARCH_SHEAR_ZC_CAND]);;

let BEAL_EDWARDS_SEARCH_SHEAR_ZC_ALL = prove
 (`pbeal_sv_upto beal_edwards_search_shear_zrow 301
   ==> !v x y. beal_edwards_candidate v x y (&0)
               ==> MEM v beal_edwards_search_forms`,
  REWRITE_TAC[pbeal_sv_upto; beal_edwards_search_shear_zrow;
              beal_edwards_search_shear_zc; FORALL_PAIR_THM] THEN
  DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`a0:int`; `a1:int`; `a2:int`; `a3:int`; `a4:int`; `a5:int`; `a6:int`;
    `a7:int`; `a8:int`; `a9:int`; `a10:int`; `a11:int`; `a12:int`;
    `x:int`; `y:int`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_EDWARDS_SEARCH_SHEAR_ZC_CAND) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  SUBGOAL_THEN `?n. n < 301 /\ a1:int = &n`
   (X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
  THENL
   [EXISTS_TAC `num_of_int a1` THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

(* A prime p > 3 dividing 4 b divides the slot 2: the class is reduced to    *)
(* its part where p divides.                                                 *)

let BEAL_EDWARDS_SEARCH_SHEAR_ZC_PRIME = prove
 (`!b D p k M c c' B.
        prime p ==> ~(p = 3) ==> &4 * b = D ==> &p * k = D
        ==> coprime(M,p) ==> c' MOD M = c ==> c' MOD p = 0 ==> c' < M * p
        ==> beal_edwards_search_shear_cls
              (beal_edwards_search_shear_zc b) B (M * p) c'
        ==> beal_edwards_search_shear_cls
              (beal_edwards_search_shear_zc b) B M c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_edwards_search_shear_cls] THEN DISCH_TAC THEN
  X_GEN_TAC `a:int` THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `(&p:int) divides a` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `a:int`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `(&c':int) rem &(M * p) = &c'` (SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]; ALL_TAC] THEN
    REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC INT_CONG_CHINESE THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM INT_REM_EQ; INT_OF_NUM_REM];
      MATCH_MP_TAC(INTEGER_RULE
       `(n:int) divides x /\ n divides y ==> (x == y) (mod n)`) THEN
      ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_MOD]];
    REWRITE_TAC[beal_edwards_search_shear_zc] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o el 3 o CONJUNCTS o
      MATCH_MP BEAL_EDWARDS_SEARCH_SHEAR_ZC_CAND) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(&p:int) divides &3 * a pow 2` MP_TAC THENL
     [SUBGOAL_THEN `&3 * (a:int) pow 2 = &p * (k * a3)` SUBST1_TAC THENL
       [UNDISCH_TAC `&4 * b * a3:int = &3 * a pow 2` THEN
        UNDISCH_TAC `&p * k:int = &4 * b` THEN CONV_TAC INT_RING;
        SPEC_TAC(`&p:int`,`n:int`) THEN CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`&p:int`; `&3:int`; `(a:int) pow 2`] INT_PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[INT_PRIME; GSYM num_divides] THEN
    MATCH_MP_TAC(TAUT `~p /\ (q ==> r) ==> p \/ q ==> r`) THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`p:num`; `3`] DIVIDES_PRIME_PRIME) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
      SIMP_TAC[];
      ASM_SMT_TAC[INT_PRIME_DIVPOW; INT_PRIME]]]);;

let BEAL_EDWARDS_SEARCH_SHEAR_ZC_PRIME2 = prove
 (`!b D p k M c c' B M'.
        prime p ==> ~(p = 3) ==> &4 * b = D ==> &p * k = D
        ==> coprime(M,p) ==> c' MOD M = c ==> c' MOD p = 0
        ==> M * p = M' ==> c' < M'
        ==> beal_edwards_search_shear_cls
              (beal_edwards_search_shear_zc b) B M' c'
        ==> beal_edwards_search_shear_cls
              (beal_edwards_search_shear_zc b) B M c`,
  ASM_SMT_TAC[BEAL_EDWARDS_SEARCH_SHEAR_ZC_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The OCaml functions of the computations C2 and C3.                        *)
(* ------------------------------------------------------------------------- *)

module Beal_edwards_search_shear = struct

let ni = Num.num_of_int
let izero = ni 0

let iadd_tm = `(+):int->int->int` and isub_tm = `(-):int->int->int`
and imul_tm = `( * ):int->int->int` and ineg_tm = `(--):int->int`
and ipow_tm = `(pow):int->num->int` and irem_tm = `(rem):int->int->int`
and iofnum_tm = `int_of_num` and idiv_tm = `int_divides`
and nmul_tm = `( * ):num->num->num` and nadd_tm = `(+):num->num->num`
and nle_tm = `(<=):num->num->bool` and suc_tm = `SUC`
and false_tm = `F` and izero_tm = `&0:int`

let mk2 op a b = mk_comb(mk_comb(op,a),b)
let num k = mk_small_numeral k
let inum k = mk_comb(iofnum_tm,num k)
let itm x = mk_intconst x                     (* an integer numeral          *)
let itmi k = mk_intconst (ni k)

let sp th = let vs,_ = strip_forall(concl th) in (vs,SPECL vs th)

let inst (vs,th) tms =
  let rec zp ts vs = match ts with
      [] -> []
    | t::ts' -> (t,hd vs) :: zp ts' (tl vs) in
  INST (zp tms vs) th

let nred tm = EQT_ELIM(NUM_REDUCE_CONV tm)
let ired tm = EQT_ELIM(INT_REDUCE_CONV tm)

(* the value of an integer expression, the variables being given *)

let rec ieval (env : (term * Num.num) list) tm =
  if is_var tm then assoc tm env
  else if is_intconst tm then dest_intconst tm
  else
    let op,args = strip_comb tm in
    match args with
      [a] when op = ineg_tm -> Num.minus_num (ieval env a)
    | [a;b] when op = iadd_tm -> Num.add_num (ieval env a) (ieval env b)
    | [a;b] when op = isub_tm -> Num.sub_num (ieval env a) (ieval env b)
    | [a;b] when op = imul_tm -> Num.mult_num (ieval env a) (ieval env b)
    | [a;b] when op = ipow_tm ->
        Num.power_num (ieval env a) (ni (dest_small_numeral b))
    | _ -> failwith "ieval"

(* The coefficients of the shear: slot i of beal_edwards_shear_int c a is    *)
(* the sum over j <= i of k(i,j) * a^(i-j) * c_j; they are read off the      *)
(* definition.                                                               *)

let shear_coeff =
  let ct = `(c0:int,c1:int,c2:int,c3:int,c4:int,c5:int,c6:int,c7:int,c8:int,
             c9:int,c10:int,c11:int,c12:int)` and av = `a:int` in
  let cvars = striplist dest_pair ct in
  let slots = striplist dest_pair (rand(concl(REWRITE_CONV
    [beal_edwards_shear_int]
    (list_mk_comb(`beal_edwards_shear_int`,[ct; av]))))) in
  Array.of_list (map (fun e ->
    Array.of_list (map (fun cj ->
      ieval ((av,ni 1) :: map (fun c -> (c,if c = cj then ni 1 else ni 0))
                                   cvars) e) cvars)) slots)

let shear_slot (c : Num.num array) i a =
  let acc = ref izero in
  for j = 0 to i do
    acc := Num.add_num (Num.mult_num (!acc) a)
                       (Num.mult_num shear_coeff.(i).(j) c.(j))
  done;
  !acc

(* |- pbeal_sv_upto P n from the theorems |- P k for k < n *)

let chain =
  let z_sp = sp PBEAL_SV_UPTO_0 and s_sp = sp PBEAL_SV_UPTO_SUC in
  fun qpred n (f : int -> thm) ->
    let th = ref (inst z_sp [qpred]) in
    for k = 0 to n - 1 do
      th := MP (MP (MP (inst s_sp [qpred; num k; num (k + 1)])
                       (NUM_SUC_CONV (mk_comb(suc_tm,num k)))) (!th)) (f k)
    done;
    !th

(* |- &d divides tm for a closed integer expression tm with value d * k *)

let divides_thm =
  let d_sp = sp BEAL_EDWARDS_SEARCH_SHEAR_DIVIDES in
  fun d tm ->
    let v = ieval [] tm in
    let k = Num.quo_num v (ni d) in
    let th1 = INT_REDUCE_CONV tm in
    let th2 = INT_MUL_CONV (mk2 imul_tm (inum d) (itm k)) in
    MP (inst d_sp [inum d; itm k; tm]) (TRANS th2 (SYM th1))

(* ------------------------------------------------------------------------- *)
(* The tree of classes of an integer variable a with abs a < B, for a        *)
(* property P. A class a rem M = c is dead when a divisibility D | u + w a^2 *)
(* that P needs fails modulo a prime power q on the whole class; the members *)
(* of the other classes are settled one by one. The problem gives the        *)
(* factorization of D, the residue of u + w c^2 modulo q, the theorem of a   *)
(* dead class and the theorem of a member. A class is split along a prime of *)
(* D as long as that can exclude something and the class has more members    *)
(* than the split has parts.                                                 *)
(* ------------------------------------------------------------------------- *)

type problem = {
  ptm : term;                               (* the property P                *)
  pb : int;                                 (* the bound B                   *)
  pfac : (int * int) list;                  (* the prime powers of D         *)
  presid : int -> int -> int;               (* c, q: (u + w c^2) mod q       *)
  pkill : int -> int -> int -> int -> thm;  (* q, M, c, r: the class is dead *)
  pprime : (int -> int -> int -> int -> thm -> thm) option;
                                            (* p, M, c, c', the class c' mod *)
                                            (* M p: the class c mod M, when  *)
                                            (* a prime p of D must divide a  *)
  pmember : int -> thm}                     (* v: |- P v                     *)

let cls_c = `beal_edwards_search_shear_cls`
and clsj_c = `beal_edwards_search_shear_clsj`
and memj_c = `beal_edwards_search_shear_memj`

let count_node = ref 0 and count_dead = ref 0 and count_member = ref 0

let rec vp p n = if n = 0 then 1000 else if n mod p = 0 then 1 + vp p (n / p)
                 else 0

let rec ipow p j = if j = 0 then 1 else p * ipow p (j - 1)

let tree =
  let split_sp = sp BEAL_EDWARDS_SEARCH_SHEAR_SPLIT
  and clsj_sp = sp BEAL_EDWARDS_SEARCH_SHEAR_CLSJ
  and memb_sp = sp BEAL_EDWARDS_SEARCH_SHEAR_MEMB
  and memj_sp = sp BEAL_EDWARDS_SEARCH_SHEAR_MEMJ in
  fun pr ->
    let ptm = pr.ptm and b = pr.pb in
    let btm = num b in
    let rec node m c (ks : int list) =
      count_node := !count_node + 1;
      (* the precision available for each prime, and a kill *)
      let js = map2 (fun (p,e) k -> min e (min (2 * k) (k + vp p (2 * c))))
                    pr.pfac ks in
      let rec findkill fac js = match fac,js with
          (p,e)::frest,j::jrest ->
            let rec least i =
              if i > j then 0 else
              if pr.presid c (ipow p i) <> 0 then ipow p i
              else least (i + 1) in
            let q = least 1 in
            if q > 0 then q else findkill frest jrest
        | _ -> 0 in
      let q = findkill pr.pfac js in
      (* the members: c + m * (j - l), j < n *)
      let l = max 0 ((c + b + m - 1) / m - 1) in
      let n = max 0 ((b + m * l - c + m - 1) / m) in
      let rec pick fac js ks = match fac,js,ks with
          (p,e)::frest,j::jrest,k::krest ->
            if j < e then (p,e,k,(k + 1)::krest)
            else (let (p',e',k',ks') = pick frest jrest krest in
                  (p',e',k',k::ks'))
        | _ -> (0,0,0,ks) in
      let (p,e,k,ks') = pick pr.pfac js ks in
      if q > 0 then
        (count_dead := !count_dead + 1; pr.pkill q m c (pr.presid c q))
      else if p = 0 || n <= p && not (pr.pprime <> None && p >= 11) then
        (let qpred = list_mk_comb(memj_c,[ptm; num m; num c; num l]) in
         let f j =
           let v = c + m * (j - l) in
           let th0 = inst memj_sp [ptm; num m; num c; num l; num j; itmi v] in
           count_member := !count_member + 1;
           MP (MP th0 (INT_REDUCE_CONV (lhand(lhand(concl th0)))))
              (pr.pmember v) in
         let up = chain qpred n f in
         let th0 = inst memb_sp [ptm; btm; num m; num c; num l; num n] in
         let th1 = MP th0 (nred (lhand(concl th0))) in
         let th2 = MP th1 (nred (lhand(concl th1))) in
         let th3 = MP th2 (nred (lhand(concl th2))) in
         MP th3 up)
      else
        match pr.pprime with
          Some f when p >= 11 && k = 0 && e <= 2 ->
            (* the part of the class where p divides *)
            (let rec findt t = if (c + t * m) mod p = 0 then t
                               else findt (t + 1) in
             let c' = c + findt 0 * m in
             f p m c c' (node (m * p) c' ks'))
        | _ ->
        (* split along p *)
        (let m' = m * p in
         let qpred = list_mk_comb(clsj_c,[ptm; btm; num m; num p; num c]) in
         let f t =
           let u = t * m in
           let c' = c + u in
           let th0 = inst clsj_sp
             [ptm; btm; num m; num p; num c; num t; num m'; num u; num c'] in
           let th1 = MP th0 (NUM_MULT_CONV (mk2 nmul_tm (num m) (num p))) in
           let th2 = MP th1 (NUM_MULT_CONV (mk2 nmul_tm (num t) (num m))) in
           let th3 = MP th2 (NUM_ADD_CONV (mk2 nadd_tm (num c) (num u))) in
           MP th3 (node m' c' ks') in
         let up = chain qpred p f in
         let th0 = inst split_sp [ptm; btm; num m; num p; num c] in
         MP (MP th0 (nred (lhand(concl th0)))) up) in
    node 1 0 (map (fun _ -> 0) pr.pfac)

(* |- prime p *)

let prime_thm =
  let memo : (int,thm) Hashtbl.t = Hashtbl.create 100 in
  let prime_c = `prime` in
  fun p ->
    try Hashtbl.find memo p with Not_found ->
      (let th = EQT_ELIM (PRIME_CONV (mk_comb(prime_c,num p))) in
       Hashtbl.add memo p th; th)

(* the prime factorization of a positive number *)

let factor n =
  let rec go n p acc =
    if n = 1 then List.rev acc else
    if p * p > n then List.rev ((n,1) :: acc) else
    if n mod p = 0 then
      (let rec strip n e = if n mod p = 0 then strip (n / p) (e + 1)
                           else (n,e) in
       let (n',e) = strip n 0 in go n' (p + 1) ((p,e) :: acc))
    else go n (p + 1) acc in
  go n 2 []

(* ------------------------------------------------------------------------- *)
(* The list of the forms: |- MEM f beal_edwards_search_forms, by the values. *)
(* ------------------------------------------------------------------------- *)

let key_of (l : Num.num list) = String.concat "," (map Num.string_of_num l)

let fty = type_of (hd (dest_list (rand(concl beal_edwards_search_forms))))
let mem_c =
  rator(mk_icomb(`MEM:A->A list->bool`,
                 hd (dest_list (rand(concl beal_edwards_search_forms)))))
let forms_c = lhand(concl beal_edwards_search_forms)

let formtab : (string,thm) Hashtbl.t =
  let tab = Hashtbl.create 1000 in
  let def = beal_edwards_search_forms in
  let els = Array.of_list (dest_list (rand(concl def))) in
  let k = Array.length els in
  let hth = prove(`!(h:A) t. MEM h (CONS h t)`,REWRITE_TAC[MEM])
  and tth = prove
   (`!(a:A) h t. MEM a t ==> MEM a (CONS h t)`,SIMP_TAC[MEM]) in
  let head_sp = sp (INST_TYPE [fty,`:A`] hth)
  and tail_sp = sp (INST_TYPE [fty,`:A`] tth) in
  let suff = Array.make (k + 1) (mk_list([],fty)) in
  for i = k - 1 downto 0 do suff.(i) <- mk_cons els.(i) suff.(i + 1) done;
  let memth = Array.make k TRUTH in
  for i = k - 1 downto 0 do
    for j = i + 1 to k - 1 do
      memth.(j) <- MP (inst tail_sp [els.(j); els.(i); suff.(i + 1)]) memth.(j)
    done;
    memth.(i) <- inst head_sp [els.(i); suff.(i + 1)]
  done;
  let sdef = SYM def in
  for i = 0 to k - 1 do
    let th = EQ_MP (AP_TERM (mk_comb(mem_c,els.(i))) sdef) memth.(i) in
    Hashtbl.add tab (key_of (map dest_intconst (striplist dest_pair els.(i))))
                th
  done;
  tab

(* |- (x0,...,x12) = (y0,...,y12) from the equations of the components *)

let rec tuple_eq tm (eqs : thm list) =
  match eqs with
    [e] -> e
  | e::rest ->
      let c = rator(rator tm) in
      MK_COMB (AP_TERM c e,tuple_eq (rand tm) rest)
  | [] -> failwith "tuple_eq"

(* ------------------------------------------------------------------------- *)
(* The equations of the slots: theorems  hyps |- d_i * a_i = e_i, where e_i  *)
(* is an expression in the variable of the tree (and closed otherwise) and   *)
(* d_i a numeral; their use for a member.                                    *)
(* ------------------------------------------------------------------------- *)

let nodiv_sp = sp BEAL_EDWARDS_SEARCH_SHEAR_NODIV
and cancel_sp = sp BEAL_EDWARDS_SEARCH_SHEAR_CANCEL

(* from |- d * a = e (e closed): the value w of e and |- d * a = w *)

let slot_value th =
  let th' = CONV_RULE (RAND_CONV INT_REDUCE_CONV) th in
  (dest_intconst (rand(concl th')),th')

(* from |- d * a = w with d not dividing w: |- F *)

let slot_fails th =
  let dtm = lhand(lhand(concl th)) and atm = rand(lhand(concl th))
  and wtm = rand(concl th) in
  let rth = INT_REM_CONV (mk2 irem_tm wtm dtm) in
  let r = rand(rand(concl rth)) in
  let th0 = inst nodiv_sp [dtm; atm; wtm; r] in
  let th1 = MP (MP th0 th) rth in
  MP th1 (EQT_ELIM (NUM_REDUCE_CONV (lhand(concl th1))))

(* from |- d * a = w with w = d * f, and |- ~(d = &0): |- a = f *)

let slot_solves th f nzth =
  let dtm = lhand(lhand(concl th)) and atm = rand(lhand(concl th))
  and wtm = rand(concl th) in
  let ftm = itm f in
  let th0 = inst cancel_sp [dtm; atm; ftm; wtm] in
  MP (MP (MP th0 th) (INT_MUL_CONV (mk2 imul_tm dtm ftm))) nzth

(* |- ~(d = &0) for the numeral d of a slot equation |- d * a = e *)

let slot_nonzero th =
  let dtm = lhand(lhand(concl th)) in
  EQT_ELIM (INT_REDUCE_CONV (mk_neg(mk_eq(dtm,izero_tm))))

end;;

(* ------------------------------------------------------------------------- *)
(* C2: one triple (z,y,x) of the list of squares. The theorem is             *)
(* |- !v. beal_edwards_candidate v x y z ==> MEM v beal_edwards_search_forms.*)
(* ------------------------------------------------------------------------- *)

let beal_edwards_search_shear_nz_triple =
  let module Sh = Beal_edwards_search_shear in
  let vt = `(a0:int,a1:int,a2:int,a3:int,a4:int,a5:int,a6:int,a7:int,a8:int,
             a9:int,a10:int,a11:int,a12:int)` in
  let avars = striplist dest_pair vt in
  let a1v = el 1 avars in
  let others = hd avars :: tl (tl avars) in
  let nz_c = `beal_edwards_search_shear_nz`
  and chartz_c = `beal_edwards_chartz_int`
  and one_tm = `&1:int` in
  let gen_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_NZ_GEN
  and kill_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_NZ_KILL
  and kill1_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_NZ_KILL1
  and r1_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_NZ_RANGE1
  and r2_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_NZ_RANGE2
  and root_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_ROOT
  and all_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_NZ_ALL in
  fun (ztm,ytm,xtm) ->
    let z = Num.int_of_num (dest_intconst ztm)
    and y = Num.int_of_num (dest_intconst ytm) in
    let az = abs z in
    (* the chart and the equations of the slots *)
    let cth = (REWR_CONV beal_edwards_chartz_int THENC INT_REDUCE_CONV)
              (list_mk_comb(chartz_c,[xtm; ytm; ztm])) in
    let ctms = striplist dest_pair (rand(concl cth)) in
    let cvals = Array.of_list (map dest_intconst ctms) in
    let gth = Sh.inst gen_sp (avars @ [xtm; ytm; ztm] @ ctms) in
    let candtm = lhand(concl gth) in
    let eth = MP (UNDISCH gth) cth in
    let bound_th = CONJUNCT1 eth in
    let slot_ths = Array.of_list (CONJUNCTS (CONJUNCT2 eth)) in
    let zpow = Array.make 13 TRUTH and zpow_done = Array.make 13 false in
    let slot i =
      (* cand |- d_i * a_i = e_i with the numeral d_i = z^i, the closed      *)
      (* products in e_i reduced                                             *)
      (if not zpow_done.(i) then
         (zpow.(i) <- CONV_RULE
            (LAND_CONV (LAND_CONV INT_POW_CONV) THENC
             RAND_CONV INT_REDUCE_CONV) slot_ths.(i);
          zpow_done.(i) <- true));
      zpow.(i) in
    let zi i = Num.power_num (Sh.ni z) (Sh.ni i) in
    let nzth = Array.make 13 TRUTH and nzth_done = Array.make 13 false in
    let nonzero i =
      (if not nzth_done.(i) then
         (nzth.(i) <- Sh.slot_nonzero (slot i); nzth_done.(i) <- true));
      nzth.(i) in
    (* the value of the slot i of the shear by v *)
    let slot_num i v = Sh.shear_slot cvals i (Sh.ni v) in
    (* the property and its introduction from cand |- F or cand |- MEM *)
    let ptm = list_mk_comb(nz_c,[xtm; ytm; ztm]) in
    let nz_def = SPECL [xtm; ytm; ztm] beal_edwards_search_shear_nz in
    let intro vtm th =
      (* th: cand[v] |- MEM (a0,v,a2,...) forms *)
      let cand_v = vsubst [vtm,a1v] candtm in
      EQ_MP (SYM (SPEC vtm nz_def)) (GENL others (DISCH cand_v th)) in
    let memtm vtm =
      mk_comb(mk_comb(Sh.mem_c,vsubst [vtm,a1v] vt),Sh.forms_c) in
    let member v =
      let vtm = Sh.itmi v in
      let inst_slot i = INST [vtm,a1v] (slot i) in
      (* the first slot that is not divisible *)
      let rec first i =
        if i > 12 then 0 else
        if Num.sign_num (Num.mod_num (slot_num i v) (Num.abs_num (zi i))) <> 0
        then i else first (i + 1) in
      let i0 = first 2 in
      if i0 > 0 then
        (let _,th = Sh.slot_value (inst_slot i0) in
         intro vtm (CONTR (memtm vtm) (Sh.slot_fails th)))
      else
        (let fs = Array.init 13 (fun i ->
           if i = 1 then Sh.ni v else Num.quo_num (slot_num i v) (zi i)) in
         let eq i = Sh.slot_solves (snd (Sh.slot_value (inst_slot i))) fs.(i)
                                   (nonzero i) in
         if Num.gt_num (Num.abs_num fs.(2)) (Sh.ni (abs v + 2 * az)) then
           (* the bound on the slot 2 fails *)
           (let th1 = SUBS [eq 2] (INST [vtm,a1v] bound_th) in
            intro vtm (CONTR (memtm vtm)
                         (EQ_MP (INT_REDUCE_CONV (concl th1)) th1)))
         else
           (let mth =
              try Hashtbl.find Sh.formtab (Sh.key_of (Array.to_list fs))
              with Not_found -> failwith
                ("beal_edwards_search_shear_nz_triple: a form that is not \
                  in the list: " ^ Sh.key_of (Array.to_list fs)) in
            let eqs = map (fun i -> if i = 1 then REFL vtm else eq i)
                          (0 -- 12) in
            let teq = Sh.tuple_eq (vsubst [vtm,a1v] vt) eqs in
            let th = EQ_MP (SYM (AP_THM (AP_TERM Sh.mem_c teq) Sh.forms_c))
                           mth in
            intro vtm th)) in
    (* the range *)
    let b1 = (600 + az) / 2 + 1 in
    let ok2 b = az <= b && 2 * z * z + abs y < b * (b - az) in
    let rec least b = if ok2 b then b else least (b + 1) in
    let b2 = least az in
    let b = min b1 b2 in
    let btm = Sh.num b in
    let range_th =
      let th0 = Sh.inst (if b1 <= b2 then r1_sp else r2_sp)
                        [xtm; ytm; ztm; btm] in
      MP th0 (Sh.ired (lhand(concl th0))) in
    (* the kills *)
    let fac = Sh.factor az in
    let resid c q = (((y + c * c) mod q) + q) mod q in
    let qzmemo : (int,thm) Hashtbl.t = Hashtbl.create 20 in
    let kill q m c r =
      let ktm = Sh.itmi (z / q) in
      let qz =
        try Hashtbl.find qzmemo q with Not_found ->
          (let th = INT_MUL_CONV (Sh.mk2 Sh.imul_tm (Sh.inum q) ktm) in
           Hashtbl.add qzmemo q th; th) in
      let rtm = Sh.mk2 Sh.irem_tm
        (Sh.mk2 Sh.iadd_tm ytm
           (Sh.mk2 Sh.imul_tm one_tm
              (Sh.mk2 Sh.ipow_tm (Sh.inum c) (Sh.num 2)))) (Sh.inum q) in
      let rth = INT_REDUCE_CONV rtm in
      if m mod q = 0 then
        (let th0 = Sh.inst kill1_sp
           [xtm; ytm; ztm; Sh.num q; ktm; Sh.num m; Sh.num (m / q); Sh.num c;
            Sh.num r; btm] in
         let th1 = MP (MP (MP th0 qz)
           (NUM_MULT_CONV (Sh.mk2 Sh.nmul_tm (Sh.num q) (Sh.num (m / q)))))
           rth in
         MP th1 (Sh.nred (lhand(concl th1))))
      else
        (let th0 = Sh.inst kill_sp
           [xtm; ytm; ztm; Sh.num q; ktm; Sh.num m; Sh.num c; Sh.num r;
            btm] in
         let th1 = MP th0 qz in
         let th2 = MP th1 (Sh.divides_thm q (rand(lhand(concl th1)))) in
         let th3 = MP th2 (Sh.divides_thm q (rand(lhand(concl th2)))) in
         let th4 = MP th3 rth in
         MP th4 (Sh.nred (lhand(concl th4)))) in
    let pr = { Sh.ptm = ptm; Sh.pb = b; Sh.pfac = fac; Sh.presid = resid;
               Sh.pkill = kill; Sh.pprime = None; Sh.pmember = member } in
    let cls_th = Sh.tree pr in
    let all_th = MP (MP (Sh.inst root_sp [ptm; btm]) cls_th) range_th in
    MP (Sh.inst all_sp [xtm; ytm; ztm]) all_th;;

(* ------------------------------------------------------------------------- *)
(* C3: one value b of the slot 1, 0 < b <= 300. The theorem is               *)
(* |- beal_edwards_search_shear_zrow b.                                      *)
(* ------------------------------------------------------------------------- *)

let beal_edwards_search_shear_zc_row =
  let module Sh = Beal_edwards_search_shear in
  let vt = `(a0:int,a1:int,a2:int,a3:int,a4:int,a5:int,a6:int,a7:int,a8:int,
             a9:int,a10:int,a11:int,a12:int)` in
  let avars = striplist dest_pair vt in
  let a1v = el 1 avars and a2v = el 2 avars in
  let xv = `x:int` and yv = `y:int` and sv = `s:int` in
  let others = hd avars :: tl (tl (tl avars)) @ [xv; yv] in
  let zc_c = `beal_edwards_search_shear_zc`
  and three_tm = `&3:int` and four_tm = `&4:int` in
  let gen_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_ZC_GEN
  and kill_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_ZC_KILL
  and kill1_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_ZC_KILL1
  and prime_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_ZC_PRIME2
  and range_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_ZC_RANGE
  and root_sp = Sh.sp BEAL_EDWARDS_SEARCH_SHEAR_ROOT in
  fun b ->
    let btm = Sh.inum b in
    (* the chart and the equations of the slots *)
    let cth = CONV_RULE (RAND_CONV INT_REDUCE_CONV)
      (SPECL [Sh.mk2 Sh.ipow_tm btm (Sh.num 3);
              mk_comb(Sh.ineg_tm,Sh.mk2 Sh.ipow_tm btm (Sh.num 2))]
             BEAL_EDWARDS_SEARCH_SHEAR_ZC_CHART) in
    let etms = striplist dest_pair (rand(concl cth)) in
    let evals = Array.of_list (map dest_intconst etms) in
    let gth = Sh.inst gen_sp
      (hd avars :: btm :: tl (tl avars) @ [xv; yv] @ etms @ [sv]) in
    let candtm = lhand(concl gth) in
    let eth = UNDISCH (MP (UNDISCH gth) cth) in
    let slot_ths = Array.of_list (CONJUNCTS eth) in
    let red = Array.make 13 TRUTH and red_done = Array.make 13 false in
    let slot i =
      (* cand, s = --(&b * a2) |- d_i * a_i = e_i with the numeral d_i *)
      (if not red_done.(i) then
         (red.(i) <- CONV_RULE
            (LAND_CONV (LAND_CONV INT_REDUCE_CONV) THENC
             RAND_CONV INT_REDUCE_CONV) slot_ths.(i);
          red_done.(i) <- true));
      red.(i) in
    let d = Sh.ni (-(2 * b * b)) in
    let di i = Num.power_num d (Sh.ni i) in
    let nzth = Array.make 13 TRUTH and nzth_done = Array.make 13 false in
    let nonzero i =
      (if not nzth_done.(i) then
         (nzth.(i) <- Sh.slot_nonzero (slot i); nzth_done.(i) <- true));
      nzth.(i) in
    let slot_num i v = Sh.shear_slot evals i (Sh.ni (-(b * v))) in
    let ptm = mk_comb(zc_c,btm) in
    let zc_def = SPEC btm beal_edwards_search_shear_zc in
    let tuple vtm = vsubst [btm,a1v; vtm,a2v] vt in
    let intro vtm th =
      let cand_v = vsubst [vtm,a2v] candtm in
      EQ_MP (SYM (SPEC vtm zc_def)) (GENL others (DISCH cand_v th)) in
    let memtm vtm = mk_comb(mk_comb(Sh.mem_c,tuple vtm),Sh.forms_c) in
    let member v =
      let vtm = Sh.itmi v in
      let stm = Sh.itmi (-(b * v)) in
      let sth = SYM (INT_REDUCE_CONV
        (mk_comb(Sh.ineg_tm,Sh.mk2 Sh.imul_tm btm vtm))) in
      let inst_slot i = PROVE_HYP sth (INST [vtm,a2v; stm,sv] (slot i)) in
      let rec first i =
        if i > 12 then 0 else
        if Num.sign_num (Num.mod_num (slot_num i v) (Num.abs_num (di i))) <> 0
        then i else first (i + 1) in
      let i0 = first 3 in
      if i0 > 0 then
        (let _,th = Sh.slot_value (inst_slot i0) in
         intro vtm (CONTR (memtm vtm) (Sh.slot_fails th)))
      else
        (let fs = Array.init 13 (fun i ->
           if i = 1 then Sh.ni b else if i = 2 then Sh.ni v
           else Num.quo_num (slot_num i v) (di i)) in
         let eq i = Sh.slot_solves (snd (Sh.slot_value (inst_slot i))) fs.(i)
                                   (nonzero i) in
         let mth =
           try Hashtbl.find Sh.formtab (Sh.key_of (Array.to_list fs))
           with Not_found -> failwith
             ("beal_edwards_search_shear_zc_row: a form that is not in the \
               list: " ^ Sh.key_of (Array.to_list fs)) in
         let eqs = map (fun i ->
           if i = 1 then REFL btm else if i = 2 then REFL vtm else eq i)
           (0 -- 12) in
         let teq = Sh.tuple_eq (tuple vtm) eqs in
         intro vtm
           (EQ_MP (SYM (AP_THM (AP_TERM Sh.mem_c teq) Sh.forms_c)) mth)) in
    (* the range and the kills *)
    let bb = b + 1 in
    let bbtm = Sh.num bb in
    let range_th =
      let th0 = Sh.inst range_sp [btm; bbtm] in
      MP th0 (Sh.ired (lhand(concl th0))) in
    let dd = 4 * b in
    let dth = INT_MUL_CONV (Sh.mk2 Sh.imul_tm four_tm btm) in
    let ddtm = rand(concl dth) in
    (* 4 b divides 3 c^2 if and only if 4 b / gcd(4 b,3) divides c^2: the   *)
    (* classes are split along the prime powers of the latter               *)
    let fac = Sh.factor (if dd mod 3 = 0 then dd / 3 else dd) in
    let resid c q = (3 * c * c) mod q in
    let qzmemo : (int,thm) Hashtbl.t = Hashtbl.create 20 in
    let kill q m c r =
      let ktm = Sh.inum (dd / q) in
      let qz =
        try Hashtbl.find qzmemo q with Not_found ->
          (let th = INT_MUL_CONV (Sh.mk2 Sh.imul_tm (Sh.inum q) ktm) in
           Hashtbl.add qzmemo q th; th) in
      let rtm = Sh.mk2 Sh.irem_tm
        (Sh.mk2 Sh.iadd_tm Sh.izero_tm
           (Sh.mk2 Sh.imul_tm three_tm
              (Sh.mk2 Sh.ipow_tm (Sh.inum c) (Sh.num 2)))) (Sh.inum q) in
      let rth = INT_REDUCE_CONV rtm in
      if m mod q = 0 then
        (let th0 = Sh.inst kill1_sp
           [btm; ddtm; Sh.num q; ktm; Sh.num m; Sh.num (m / q); Sh.num c;
            Sh.num r; bbtm] in
         let th1 = MP (MP (MP (MP th0 dth) qz)
           (NUM_MULT_CONV (Sh.mk2 Sh.nmul_tm (Sh.num q) (Sh.num (m / q)))))
           rth in
         MP th1 (Sh.nred (lhand(concl th1))))
      else
        (let th0 = Sh.inst kill_sp
           [btm; ddtm; Sh.num q; ktm; Sh.num m; Sh.num c; Sh.num r; bbtm] in
         let th1 = MP (MP th0 dth) qz in
         let th2 = MP th1 (Sh.divides_thm q (rand(lhand(concl th1)))) in
         let th3 = MP th2 (Sh.divides_thm q (rand(lhand(concl th2)))) in
         let th4 = MP th3 rth in
         MP th4 (Sh.nred (lhand(concl th4)))) in
    let prime_step p m c c' th =
      let th0 = Sh.inst prime_sp
        [btm; ddtm; Sh.num p; Sh.inum (dd / p); Sh.num m; Sh.num c;
         Sh.num c'; bbtm; Sh.num (m * p)] in
      let th1 = MP (MP (MP th0 (Sh.prime_thm p))
                       (Sh.nred (lhand(rand(concl th0))))) dth in
      let th2 = MP th1 (INT_MUL_CONV (lhand(lhand(concl th1)))) in
      let th3 = MP th2 (EQT_ELIM (COPRIME_CONV (lhand(concl th2)))) in
      let th4 = MP th3 (NUM_MOD_CONV (lhand(lhand(concl th3)))) in
      let th5 = MP th4 (NUM_MOD_CONV (lhand(lhand(concl th4)))) in
      let th6 = MP th5 (NUM_MULT_CONV (lhand(lhand(concl th5)))) in
      let th7 = MP th6 (Sh.nred (lhand(concl th6))) in
      MP th7 th in
    let pr = { Sh.ptm = ptm; Sh.pb = bb; Sh.pfac = fac; Sh.presid = resid;
               Sh.pkill = kill; Sh.pprime = Some prime_step;
               Sh.pmember = member } in
    let cls_th = Sh.tree pr in
    let all_th = MP (MP (Sh.inst root_sp [ptm; bbtm]) cls_th) range_th in
    EQ_MP (SYM (SPEC (Sh.num b) beal_edwards_search_shear_zrow)) all_th;;

(* ------------------------------------------------------------------------- *)
(* C2: all the triples of the list of squares.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SHEAR_NONZERO =
  let t0 = Sys.time() in
  let n0 = !Beal_edwards_search_shear.count_node
  and d0 = !Beal_edwards_search_shear.count_dead
  and m0 = !Beal_edwards_search_shear.count_member in
  let sdef = beal_edwards_search_squares in
  let sltm = rand(concl sdef) in
  let triples = dest_list sltm in
  let tty = type_of (hd triples) in
  let ptm =
    `\t:int#int#int.
        !v. beal_edwards_candidate v (SND(SND t)) (FST(SND t)) (FST t)
            ==> MEM v beal_edwards_search_forms` in
  let ths = map (fun tt ->
    let th = match striplist dest_pair tt with
        [z;y;x] -> beal_edwards_search_shear_nz_triple (z,y,x)
      | _ -> failwith "BEAL_EDWARDS_SEARCH_SHEAR_NONZERO" in
    let eq = (BETA_CONV THENC REWRITE_CONV[FST; SND]) (mk_comb(ptm,tt)) in
    EQ_MP (SYM eq) th) triples in
  let allc = INST_TYPE [tty,hd(type_vars_in_term (concl ALL))] ALL in
  let nilc = CONJUNCT1 allc and consc = CONJUNCT2 allc in
  let pvar = rand(rator(lhand(concl nilc))) in
  let hvar = lhand(rand(lhand(concl consc)))
  and tvar = rand(rand(lhand(concl consc))) in
  let allth = itlist (fun (e,th) acc ->
      let t = rand(concl acc) in
      EQ_MP (SYM (INST [ptm,pvar; e,hvar; t,tvar] consc)) (CONJ th acc))
    (zip triples ths) (EQT_ELIM (INST [ptm,pvar] nilc)) in
  let th1 = EQ_MP (SYM (ISPECL [ptm; sltm] ALL_MEM)) allth in
  let th2 = CONV_RULE (BINDER_CONV (RAND_CONV BETA_CONV)) th1 in
  let th3 = GEN_REWRITE_RULE (BINDER_CONV o LAND_CONV o RAND_CONV)
              [SYM sdef] th2 in
  Printf.printf
    "shears, z nonzero: %d triples, %d classes, %d dead, %d slots 1 \
     settled one by one, %.1f s\n%!"
    (length triples) (!Beal_edwards_search_shear.count_node - n0)
    (!Beal_edwards_search_shear.count_dead - d0)
    (!Beal_edwards_search_shear.count_member - m0) (Sys.time() -. t0);
  th3;;

let BEAL_EDWARDS_SEARCH_FORMS_NONZERO = prove
 (`!(v:beal_edwards_form_int) (x:int) (y:int) (z:int).
        MEM (z,y,x) beal_edwards_search_squares /\
        beal_edwards_candidate v x y z
        ==> MEM v beal_edwards_search_forms`,
  ASM_SMT_TAC[BEAL_EDWARDS_SEARCH_SHEAR_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* C3: all the values 0 < b <= 300 of the slot 1.                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_EDWARDS_SEARCH_SHEAR_ZERO =
  let t0 = Sys.time() in
  let n0 = !Beal_edwards_search_shear.count_node
  and d0 = !Beal_edwards_search_shear.count_dead
  and m0 = !Beal_edwards_search_shear.count_member in
  let th = Beal_edwards_search_shear.chain
    `beal_edwards_search_shear_zrow` 301
    (fun b -> if b = 0 then BEAL_EDWARDS_SEARCH_SHEAR_ZC_ZERO
              else beal_edwards_search_shear_zc_row b) in
  Printf.printf
    "shears, z = 0: 300 values of the slot 1, %d classes, %d dead, %d slots \
     2 settled one by one, %.1f s\n%!"
    (!Beal_edwards_search_shear.count_node - n0)
    (!Beal_edwards_search_shear.count_dead - d0)
    (!Beal_edwards_search_shear.count_member - m0) (Sys.time() -. t0);
  th;;

let BEAL_EDWARDS_SEARCH_FORMS_ZERO = prove
 (`!(v:beal_edwards_form_int) (x:int) (y:int).
        beal_edwards_candidate v x y (&0)
        ==> MEM v beal_edwards_search_forms`,
  MATCH_ACCEPT_TAC
   (MP BEAL_EDWARDS_SEARCH_SHEAR_ZC_ALL BEAL_EDWARDS_SEARCH_SHEAR_ZERO));;
