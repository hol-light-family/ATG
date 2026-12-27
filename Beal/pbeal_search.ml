(* ========================================================================= *)
(* The finite search below 2^57 for the remaining signatures.                *)
(*                                                                           *)
(* Source: the paper "Beal's conjecture and primes of order three", Lemma    *)
(* 2.1, restricted to reduced exponents (3, 4 or a prime >= 5)               *)
(* with at most one 3 and at most one 4; the other signatures are excluded   *)
(* by descents and small checks in other files.                              *)
(*                                                                           *)
(* Main result: PBEAL_SV_TABLE. No a^i + b^j = c^k with a, b > 0,            *)
(* coprime(a,b), exponents i, j, k among 3, 4 and the primes from 5 to 53    *)
(* with at most one 3 and at most one 4, and c^k < 2^57 (the proposition     *)
(* pbeal_sv_tr i j k).                                                       *)
(*                                                                           *)
(* The paper enumerates 271,433,350 pairs of powers with machine integers.   *)
(* Here the search is a proof by inference, a sieve by residues              *)
(* (Beal/pbeal_search_lemmas.ml, Beal/pbeal_search_tools.ml), run in four    *)
(* families (Beal/pbeal_search_1.ml to Beal/pbeal_search_4.ml, 1554          *)
(* statements in all, one for each choice of the exponents ex <= ey of two   *)
(* enumerated terms, the exponent ez of the third term (the least of the     *)
(* three) and sum or difference). This file reduces the theorem to these     *)
(* statements:                                                               *)
(* - PBEAL_SV_RED_SUM and PBEAL_SV_RED_DIF turn a statement into the         *)
(*   equations a^i + b^j = c^k that it excludes (two for a sum, four for a   *)
(*   difference, by the position of the third term);                         *)
(* - PBEAL_SV_TABLE collects the 4004 triples (i,j,k) of exponents.          *)
(*                                                                           *)
(* Measured (one process, after the load of Beal/pbeal_prelude.ml):          *)
(*   file                    statements   rows   nodes of trees   seconds    *)
(*   pbeal_search_1.ml               28   6156          4073594      17.7    *)
(*   pbeal_search_2.ml              210   7504          1645871       9.0    *)
(*   pbeal_search_3.ml              210   7504           874199       7.3    *)
(*   pbeal_search_4.ml             1106   7790          1191350      11.2    *)
(* A node is a tested pair of bases (5005557 in all), a dead class of bases  *)
(* (1930501), a split class or a class of the last level. The rows use       *)
(* 10.2 million MP, 7.9 million CONJ, 2.1 million CONJUNCT1 or CONJUNCT2 and *)
(* 1.8 million INST in all (about 9e7 primitive inferences), and 425000      *)
(* conversions on numerals for the lemmas made on demand.                    *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 16 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/pbeal_defs.ml";;
needs "Beal/pbeal_search_lemmas.ml";;
needs "Beal/pbeal_search_tools.ml";;
needs "Beal/pbeal_search_1.ml";;
needs "Beal/pbeal_search_2.ml";;
needs "Beal/pbeal_search_3.ml";;
needs "Beal/pbeal_search_4.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* From a statement of the search to the equations it excludes.              *)
(* ------------------------------------------------------------------------- *)

let PBEAL_SV_RED_COPRIME = prove
 (`!(u:num) (v:num) (w:num).
        coprime(u,v) /\ u + v = w
        ==> coprime(v,w) /\ coprime(w,v) /\ coprime(u,w) /\ coprime(w,u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM)) THEN
  CONV_TAC NUMBER_RULE);;

let PBEAL_SV_RED_POS = prove
 (`!(c:num) (e:num). 2 <= c EXP e ==> 0 < c`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c = 0` THEN
  ASM_REWRITE_TAC[EXP_ZERO; LT_REFL] THENL
   [COND_CASES_TAC THEN ARITH_TAC; ASM_ARITH_TAC]);;

let PBEAL_SV_RED_EXP_POS = prove
 (`!(a:num) (e:num). 0 < a ==> 1 <= a EXP e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= n <=> 0 < n`; EXP_LT_0] THEN ASM_ARITH_TAC);;

let PBEAL_SV_RED_SUM_CORE = prove
 (`!nx ny ex ey ez.
        (!x. x EXP ex < 2 EXP 57 ==> x < nx) /\
        (!y. y EXP ey < 2 EXP 57 ==> y < ny) /\
        pbeal_sv_upto (pbeal_sv_row nx ex ey (pbeal_sv_sum ez)) ny
        ==> !x y z. 0 < x /\ 0 < y /\ coprime(x,y) /\
                    x EXP ex + y EXP ey = z EXP ez /\ z EXP ez < 2 EXP 57
                    ==> F`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[pbeal_sv_upto; pbeal_sv_row; pbeal_sv_all; pbeal_sv_sum] THEN
  STRIP_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:num`) THEN ASM_REWRITE_TAC[NOT_IMP] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[NOT_IMP] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[COPRIME_LEXP; COPRIME_REXP] THEN
  DISCH_THEN(MP_TAC o SPEC `z:num`) THEN ASM_REWRITE_TAC[]);;

let PBEAL_SV_RED_SUM = prove
 (`!nx ny ex ey ez.
        (!x. x EXP ex < 2 EXP 57 ==> x < nx) /\
        (!y. y EXP ey < 2 EXP 57 ==> y < ny) /\
        pbeal_sv_upto (pbeal_sv_row nx ex ey (pbeal_sv_sum ez)) ny
        ==> (!a b c. 0 < a /\ 0 < b /\ coprime(a,b) /\
                     a EXP ex + b EXP ey = c EXP ez /\ c EXP ez < 2 EXP 57
                     ==> F) /\
            (!a b c. 0 < a /\ 0 < b /\ coprime(a,b) /\
                     a EXP ey + b EXP ex = c EXP ez /\ c EXP ez < 2 EXP 57
                     ==> F)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP PBEAL_SV_RED_SUM_CORE) THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`; `b:num`; `c:num`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:num`; `a:num`; `c:num`])] THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[]);;

let PBEAL_SV_RED_DIF_CORE = prove
 (`!nx ny ex ey ez.
        (!x. x EXP ex < 2 EXP 57 ==> x < nx) /\
        (!y. y EXP ey < 2 EXP 57 ==> y < ny) /\
        pbeal_sv_upto (pbeal_sv_row nx ex ey (pbeal_sv_dif ez)) ny
        ==> !x y z. 0 < x /\ 0 < y /\ 0 < z /\
                    coprime(x EXP ex,y EXP ey) /\
                    (x EXP ex + z EXP ez = y EXP ey \/
                     y EXP ey + z EXP ez = x EXP ex) /\
                    x EXP ex < 2 EXP 57 /\ y EXP ey < 2 EXP 57 /\
                    z EXP ez < 2 EXP 57
                    ==> F`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[pbeal_sv_upto; pbeal_sv_row; pbeal_sv_all; pbeal_sv_dif] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:num`) THEN ASM_SIMP_TAC[NOT_IMP] THEN
  DISCH_THEN(MP_TAC o SPEC `x:num`) THEN ASM_SIMP_TAC[NOT_IMP] THEN
  DISCH_THEN(MP_TAC o SPEC `z:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let PBEAL_SV_RED_DIF = prove
 (`!nx ny ex ey ez.
        (!x. x EXP ex < 2 EXP 57 ==> x < nx) /\
        (!y. y EXP ey < 2 EXP 57 ==> y < ny) /\
        pbeal_sv_upto (pbeal_sv_row nx ex ey (pbeal_sv_dif ez)) ny
        ==> (!a b c. 0 < a /\ 0 < b /\ coprime(a,b) /\
                     a EXP ez + b EXP ex = c EXP ey /\ c EXP ey < 2 EXP 57
                     ==> F) /\
            (!a b c. 0 < a /\ 0 < b /\ coprime(a,b) /\
                     a EXP ez + b EXP ey = c EXP ex /\ c EXP ex < 2 EXP 57
                     ==> F) /\
            (!a b c. 0 < a /\ 0 < b /\ coprime(a,b) /\
                     a EXP ex + b EXP ez = c EXP ey /\ c EXP ey < 2 EXP 57
                     ==> F) /\
            (!a b c. 0 < a /\ 0 < b /\ coprime(a,b) /\
                     a EXP ey + b EXP ez = c EXP ex /\ c EXP ex < 2 EXP 57
                     ==> F)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP PBEAL_SV_RED_DIF_CORE) THEN
  SUBGOAL_THEN
   `!a b c i j k.
        0 < a /\ 0 < b /\ coprime(a,b) /\
        a EXP i + b EXP j = c EXP k /\ c EXP k < 2 EXP 57
        ==> 0 < c /\ a EXP i < 2 EXP 57 /\ b EXP j < 2 EXP 57 /\
            coprime(b EXP j,c EXP k) /\ coprime(c EXP k,b EXP j) /\
            coprime(a EXP i,c EXP k) /\ coprime(c EXP k,a EXP i)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a:num`; `i:num`] PBEAL_SV_RED_EXP_POS) THEN
    MP_TAC(SPECL [`b:num`; `j:num`] PBEAL_SV_RED_EXP_POS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PBEAL_SV_RED_POS THEN EXISTS_TAC `k:num` THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC PBEAL_SV_RED_COPRIME THEN
    ASM_REWRITE_TAC[COPRIME_LEXP; COPRIME_REXP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`b:num`; `c:num`; `a:num`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:num`; `b:num`; `a:num`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`; `c:num`; `b:num`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:num`; `a:num`; `b:num`])] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[ADD_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The table of triples of exponents.                                        *)
(* ------------------------------------------------------------------------- *)

let pbeal_sv_tr = new_definition
 `pbeal_sv_tr (i:num) (j:num) (k:num) <=>
    ~(i = 3 /\ j = 3) /\ ~(i = 3 /\ k = 3) /\ ~(j = 3 /\ k = 3) /\
    ~(i = 4 /\ j = 4) /\ ~(i = 4 /\ k = 4) /\ ~(j = 4 /\ k = 4)
    ==> !a b c. 0 < a /\ 0 < b /\ coprime(a,b) /\
                a EXP i + b EXP j = c EXP k /\ c EXP k < 2 EXP 57
                ==> F`;;

let pbeal_sv_tr2 = new_definition
 `pbeal_sv_tr2 (i:num) (j:num) <=>
    !k. MEM k [3;4;5;7;11;13;17;19;23;29;31;37;41;43;47;53]
        ==> pbeal_sv_tr i j k`;;

let pbeal_sv_tr3 = new_definition
 `pbeal_sv_tr3 (i:num) <=>
    !j. MEM j [3;4;5;7;11;13;17;19;23;29;31;37;41;43;47;53]
        ==> pbeal_sv_tr2 i j`;;

let PBEAL_SV_TR_INTRO = prove
 (`!i j k.
        (!a b c. 0 < a /\ 0 < b /\ coprime(a,b) /\
                 a EXP i + b EXP j = c EXP k /\ c EXP k < 2 EXP 57
                 ==> F)
        ==> pbeal_sv_tr i j k`,
  SIMP_TAC[pbeal_sv_tr]);;

let PBEAL_SV_TR_ALL16 = prove
 (`!P. P 3 /\ P 4 /\ P 5 /\ P 7 /\ P 11 /\ P 13 /\ P 17 /\ P 19 /\ P 23 /\
       P 29 /\ P 31 /\ P 37 /\ P 41 /\ P 43 /\ P 47 /\ P 53
       ==> !k. MEM k [3;4;5;7;11;13;17;19;23;29;31;37;41;43;47;53] ==> P k`,
  GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC[MEM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The theorem !a b c. ... ==> F for a valid triple (i,j,k), from the        *)
(* statement of the search that covers it.                                   *)

let pbs_triple =
  let memo : (bool * int * int * int,thm list) Hashtbl.t =
    Hashtbl.create 2000 in
  fun (i,j,k) ->
    let ((sum,ex,ey,ez) as st),idx = pbs_stmt_of (i,j,k) in
    let ths =
      try Hashtbl.find memo st with Not_found ->
      let stmt = Hashtbl.find pbs_table st in
      let red = SPECL [pbs_num (pbs_nbase ex); pbs_num (pbs_nbase ey);
                       pbs_num ex; pbs_num ey; pbs_num ez]
                      (if sum then PBEAL_SV_RED_SUM else PBEAL_SV_RED_DIF) in
      let ths = CONJUNCTS(MP red
                  (CONJ (pbs_bound ex) (CONJ (pbs_bound ey) stmt))) in
      (Hashtbl.add memo st ths; ths) in
    el idx ths;;

let PBEAL_SV_TABLE = prove
 (`!i j k. MEM i [3;4;5;7;11;13;17;19;23;29;31;37;41;43;47;53] /\
           MEM j [3;4;5;7;11;13;17;19;23;29;31;37;41;43;47;53] /\
           MEM k [3;4;5;7;11;13;17;19;23;29;31;37;41;43;47;53]
           ==> pbeal_sv_tr i j k`,
  let intro_sp = pbs_sp PBEAL_SV_TR_INTRO in
  let tr_c = `pbeal_sv_tr` and tr2_c = `pbeal_sv_tr2`
  and tr3_c = `pbeal_sv_tr3` in
  let tr i j k =
    if pbs_valid (i,j,k) then
      MP (pbs_inst intro_sp [pbs_num i; pbs_num j; pbs_num k])
         (pbs_triple (i,j,k))
    else
      prove(list_mk_comb(tr_c,[pbs_num i; pbs_num j; pbs_num k]),
            REWRITE_TAC[pbeal_sv_tr] THEN CONV_TAC NUM_REDUCE_CONV) in
  let all16 p ths =
    MP (ISPEC p PBEAL_SV_TR_ALL16) (end_itlist CONJ ths) in
  let tr2 i j =
    let th = all16 (list_mk_comb(tr_c,[pbs_num i; pbs_num j]))
                   (map (fun k -> tr i j k) pbs_exps) in
    EQ_MP (SYM(SPECL [pbs_num i; pbs_num j] pbeal_sv_tr2)) th in
  let tr3 i =
    let th = all16 (mk_comb(tr2_c,pbs_num i))
                   (map (fun j -> tr2 i j) pbs_exps) in
    EQ_MP (SYM(SPEC (pbs_num i) pbeal_sv_tr3)) th in
  let table = all16 tr3_c (map tr3 pbs_exps) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `i:num` table) THEN ASM_REWRITE_TAC[pbeal_sv_tr3] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[pbeal_sv_tr2] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
