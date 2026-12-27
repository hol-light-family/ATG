(* ========================================================================= *)
(* Diophantine models of the ring of integers in a commutative ring R.       *)
(*                                                                           *)
(* A model of Z in R is an injective map enc from the integers to the tuples *)
(* in R^K, for a finite type K, such that the set of all enc n and the       *)
(* graphs of addition and of squaring on the tuples enc n are diophantine    *)
(* over R (dio_model r enc). The graph of squaring enters the constructions  *)
(* below only as a diophantine set, so it is a parameter:                    *)
(* dio_premodel r enc SQ asks for any diophantine set SQ of pairs of tuples  *)
(* in its place, and each construction gives one diophantine set M that is   *)
(* contained in its target if SQ is contained in the graph of squaring, and  *)
(* that contains its target if SQ contains that graph. For a model, M is the *)
(* target (DIO_MODEL_MUL for the multiplication).                            *)
(*                                                                           *)
(* Multiplication (DIO_PREMODEL_MUL): the graph of multiplication, from      *)
(* 2 m n = (m + n)^2 - m^2 - n^2. The natural numbers, as the sums of four   *)
(* squares, and the order (DIO_PREMODEL_NONNEG, DIO_PREMODEL_LE). Transfer   *)
(* (DIO_PREMODEL_NDIOPHANTINE): for a set s of assignments num -> num that   *)
(* is diophantine in the sense of mrdp.ml and for every N, the families of   *)
(* tuples indexed by num whose first N members are enc(v 0), ...,            *)
(* enc(v(N - 1)) for some v in s. Hence the graph of m |-> p^m on the        *)
(* natural numbers, for every p (DIO_PREMODEL_EXP).                          *)
(*                                                                           *)
(* The integers themselves: if a diophantine relation between an element b   *)
(* of R and a tuple holds for b and enc n exactly when b is the integer n of *)
(* R, then the image of Z in R is diophantine over R (in two halves,         *)
(* INTEGERS_DIOPHANTINE_OF_RELATION). Over the rational field this image is  *)
(* the set of rational integers (RATIONAL_INTEGERS_DIOPHANTINE_OF_RELATION). *)
(*                                                                           *)
(* On the way: preimages of diophantine sets under a reindexing of the       *)
(* coordinates (DIOPHANTINE_REINDEX, and its variants for tuples joined from *)
(* blocks), equality of two blocks of coordinates (DIOPHANTINE_EQ_AT), and   *)
(* a closure property: over a field the condition p(a) <> 0 on a polynomial  *)
(* function p is diophantine (DIOPHANTINE_FIELD_POLYFUN_NONZERO, by          *)
(* p(a) w = 1).                                                              *)
(*                                                                           *)
(* Sources: G. Cornelissen, K. Zahidi, Topology of Diophantine sets: remarks *)
(* on Mazur's conjectures (Diophantine models); M. Bhargava, A. Burungale, A *)
(* Diophantine definition of Z in Q (multiplication from squaring, and the   *)
(* transfer of relations between the indices of a model, sections 1, 5 and   *)
(* 6).                                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 50 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/mrdp.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_diomodel_iface = !the_interface;;
let ellport_diomodel_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tuples joined from blocks, and reindexing of the coordinates.             *)
(* ------------------------------------------------------------------------- *)

let DIO_JOIN_EQ = prove
 (`!(a:V->A) (x:W->A) a' x'.
        dio_join a x = dio_join a' x' <=> a = a' /\ x = x'`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; dio_join]);;

let DIO_JOIN_INL_INR = prove
 (`!z:(V+W)->A. dio_join (\v. z(INL v)) (\w. z(INR w)) = z`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; dio_join]);;

let SDM_JOIN_COMPOSE = prove
 (`!(z:V->A) (f:U->V) (g:W->V).
        (\x. z(dio_join f g x)) = dio_join (\u. z(f u)) (\w. z(g w))`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; dio_join]);;

(* The preimage of a diophantine set t of tuples indexed by W under the map  *)
(* z |-> z o h, for any map h from W to the index type V; then the same for  *)
(* a set t of tuples joined from two or from three blocks.                   *)

let DIOPHANTINE_REINDEX = prove
 (`!(r:A ring) (t:(W->A)->bool) (h:W->V).
        diophantine r t
        ==> diophantine r {z:V->A | (!v. z v IN ring_carrier r) /\
                                    (\w. z(h w)) IN t}`,
  ASM_SIMP_TAC[DIOPHANTINE_PREIMAGE; RING_POLYFUN_VAR]);;

let DIOPHANTINE_REINDEX_JOIN = prove
 (`!(r:A ring) (t:((U+W)->A)->bool) (f:U->V) (g:W->V).
        diophantine r t
        ==> diophantine r
             {z:V->A | (!v. z v IN ring_carrier r) /\
                       dio_join (\u. z(f u)) (\w. z(g w)) IN t}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:((U+W)->A)->bool`;
                 `dio_join (f:U->V) (g:W->V)`] DIOPHANTINE_REINDEX) THEN
  ASM_REWRITE_TAC[SDM_JOIN_COMPOSE]);;

let DIOPHANTINE_REINDEX_JOIN3 = prove
 (`!(r:A ring) (t:(((U+W)+X)->A)->bool) (f:U->V) (g:W->V) (h:X->V).
        diophantine r t
        ==> diophantine r
             {z:V->A | (!v. z v IN ring_carrier r) /\
                       dio_join (dio_join (\u. z(f u)) (\w. z(g w)))
                                (\x. z(h x)) IN t}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:(((U+W)+X)->A)->bool`;
                 `dio_join (f:U->V) (g:W->V)`; `h:X->V`]
    DIOPHANTINE_REINDEX_JOIN) THEN
  ASM_REWRITE_TAC[SDM_JOIN_COMPOSE]);;

(* ------------------------------------------------------------------------- *)
(* Diophantine sets in the form {z | z in R^V /\ P z}: equivalent            *)
(* conditions, conjunctions, finite conjunctions, projections.               *)
(* ------------------------------------------------------------------------- *)

let SDM_CONG = prove
 (`!(r:A ring) (P:(V->A)->bool) Q.
        diophantine r {z | (!v. z v IN ring_carrier r) /\ P z} /\
        (!z. (!v. z v IN ring_carrier r) ==> (P z <=> Q z))
        ==> diophantine r {z | (!v. z v IN ring_carrier r) /\ Q z}`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let SDM_AND = prove
 (`!(r:A ring) (P:(V->A)->bool) Q.
        diophantine r {z | (!v. z v IN ring_carrier r) /\ P z} /\
        diophantine r {z | (!v. z v IN ring_carrier r) /\ Q z}
        ==> diophantine r {z | (!v. z v IN ring_carrier r) /\ P z /\ Q z}`,
  MATCH_ACCEPT_TAC DIOPHANTINE_AND);;

let SDM_FORALL_IN = prove
 (`!(r:A ring) (P:J->(V->A)->bool) s.
        FINITE s /\
        (!j. j IN s
             ==> diophantine r {z | (!v. z v IN ring_carrier r) /\ P j z})
        ==> diophantine r {z | (!v. z v IN ring_carrier r) /\
                               !j. j IN s ==> P j z}`,
  MATCH_ACCEPT_TAC DIOPHANTINE_FORALL_IN);;

let SDM_FORALL_FINITE = prove
 (`!(r:A ring) (P:J->(V->A)->bool).
        FINITE(:J) /\
        (!j. diophantine r {z | (!v. z v IN ring_carrier r) /\ P j z})
        ==> diophantine r {z | (!v. z v IN ring_carrier r) /\ !j. P j z}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:J->(V->A)->bool`; `(:J)`] SDM_FORALL_IN) THEN
  ASM_REWRITE_TAC[IN_UNIV]);;

let SDM_FORALL_LT = prove
 (`!(r:A ring) (P:num->(V->A)->bool) n.
        (!i. i < n
             ==> diophantine r {z | (!v. z v IN ring_carrier r) /\ P i z})
        ==> diophantine r {z | (!v. z v IN ring_carrier r) /\
                               !i. i < n ==> P i z}`,
  ASM_SMT_TAC[SDM_FORALL_IN; FINITE_NUMSEG_LT]);;

(* Projection along the coordinates of a block W that injects into num, in   *)
(* particular along one tuple indexed by a finite type (SDM_EXISTS_POINT).   *)

let SDM_EXISTS = prove
 (`!(r:A ring) (Q:(V->A)->(W->A)->bool).
        diophantine r {z:(V+W)->A | (!u. z u IN ring_carrier r) /\
                                   Q (\v. z(INL v)) (\w. z(INR w))} /\
        (?e:W->num. !w w'. e w = e w' ==> w = w')
        ==> diophantine r {a:V->A | (!v. a v IN ring_carrier r) /\
                                    ?b:W->A. (!w. b w IN ring_carrier r) /\
                                             Q a b}`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DIOPHANTINE_EXISTS) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; FORALL_SUM_THM; dio_join; ETA_AX] THEN
  MESON_TAC[]);;

let SDM_INJ_FINITE = prove
 (`FINITE(:K) ==> ?e:K->num. !k k'. e k = e k' ==> k = k'`,
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_COUNTABLE) THEN
  REWRITE_TAC[COUNTABLE; ge_c; le_c; IN_UNIV]);;

let SDM_INJ_PAIR = prove
 (`FINITE(:K) ==> ?e:num#K->num. !w w'. e w = e w' ==> w = w'`,
  DISCH_THEN(X_CHOOSE_TAC `e:K->num` o MATCH_MP SDM_INJ_FINITE) THEN
  EXISTS_TAC `\(i:num,k:K). NUMPAIR i (e k)` THEN
  REWRITE_TAC[FORALL_PAIR_THM; NUMPAIR_INJ; PAIR_EQ] THEN ASM_MESON_TAC[]);;

let SDM_EXISTS_POINT = prove
 (`!(r:A ring) (Q:(V->A)->(K->A)->bool).
        FINITE(:K) /\
        diophantine r {z:(V+K)->A | (!u. z u IN ring_carrier r) /\
                                   Q (\v. z(INL v)) (\k. z(INR k))}
        ==> diophantine r {a:V->A | (!v. a v IN ring_carrier r) /\
                                    ?b:K->A. (!k. b k IN ring_carrier r) /\
                                             Q a b}`,
  ASM_SMT_TAC[SDM_EXISTS; SDM_INJ_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* Equality of two blocks of coordinates, and a block of constants.          *)
(* ------------------------------------------------------------------------- *)

let DIOPHANTINE_EQ_AT = prove
 (`!(r:A ring) (f:K->V) (g:K->V).
        FINITE(:K)
        ==> diophantine r {z:V->A | (!v. z v IN ring_carrier r) /\
                                    (\k. z(f k)) = (\k. z(g k))}`,
  ASM_SIMP_TAC[FUN_EQ_THM; SDM_FORALL_FINITE; PFORM_DIOPHANTINE_EQ;
    RING_POLYFUN_VAR]);;

let DIOPHANTINE_CONST_AT = prove
 (`!(r:A ring) (f:K->V) (c:K->A).
        FINITE(:K) /\ (!k. c k IN ring_carrier r)
        ==> diophantine r {z:V->A | (!v. z v IN ring_carrier r) /\
                                    (\k. z(f k)) = c}`,
  ASM_SIMP_TAC[FUN_EQ_THM; SDM_FORALL_FINITE; PFORM_DIOPHANTINE_EQ;
    RING_POLYFUN_VAR; RING_POLYFUN_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Nonzero values over a field.                                              *)
(* ------------------------------------------------------------------------- *)

(* Over a field, x is nonzero iff x w = 1 for some w.                        *)

let DIOPHANTINE_FIELD_POLYFUN_NONZERO = prove
 (`!(r:A ring) (p:(V->A)->A).
        field r /\ ring_polyfun r p
        ==> diophantine r {a:V->A | (!v. a v IN ring_carrier r) /\
                                    ~(p a = ring_0 r)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\(a:V->A) (c:A). ring_mul r ((p:(V->A)->A) a) c = ring_1 r`]
    DIOPHANTINE_EXISTS_1) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN ASM_SMT_TAC[RING_POLYFUN_MUL;
      RING_POLYFUN_VAR; PFORM_POLYFUN_INL; RING_POLYFUN_CONST; RING_1];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[FIELD_UNIT; ring_unit; RING_POLYFUN_IN_CARRIER]);;

let DIOPHANTINE_RATIONAL_POLYFUN_NONZERO = prove
 (`!p:(V->real)->real.
        ring_polyfun rational_field p
        ==> diophantine rational_field
             {a:V->real | (!v. rational(a v)) /\ ~(p a = &0)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `p:(V->real)->real`]
    DIOPHANTINE_FIELD_POLYFUN_NONZERO) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Models of the integers.                                                   *)
(* ------------------------------------------------------------------------- *)

(* A premodel of Z in R: an injective map enc from Z to R^K, K finite, such  *)
(* that the tuples enc n form a diophantine set and so does the graph of     *)
(* addition on them, with a diophantine set SQ of pairs of tuples in the     *)
(* place of the graph of squaring. A model: SQ is that graph.                *)

let dio_premodel = new_definition
 `dio_premodel (r:A ring) (enc:int->K->A) (SQ:((K+K)->A)->bool) <=>
        FINITE(:K) /\
        (!m n. enc m = enc n ==> m = n) /\
        diophantine r {a:K->A | ?n. a = enc n} /\
        diophantine r
          {a:((K+K)+K)->A |
             ?m n. a = dio_join (dio_join (enc m) (enc n)) (enc(m + n))} /\
        diophantine r SQ`;;

let dio_model = new_definition
 `dio_model (r:A ring) (enc:int->K->A) <=>
        FINITE(:K) /\
        (!m n. enc m = enc n ==> m = n) /\
        diophantine r {a:K->A | ?n. a = enc n} /\
        diophantine r
          {a:((K+K)+K)->A |
             ?m n. a = dio_join (dio_join (enc m) (enc n)) (enc(m + n))} /\
        diophantine r
          {a:(K+K)->A | ?n. a = dio_join (enc n) (enc(n pow 2))}`;;

let DIO_MODEL_PREMODEL = prove
 (`!(r:A ring) (enc:int->K->A).
        dio_model r enc <=>
        dio_premodel r enc
          {a:(K+K)->A | ?n. a = dio_join (enc n) (enc(n pow 2))}`,
  REWRITE_TAC[dio_model; dio_premodel]);;

(* Inclusions between sets of joined tuples, pointwise.                      *)

let SDM_FORALL_JOIN = prove
 (`!P. (!x:(V+W)->A. P x) <=> (!a b. P (dio_join a b))`,
  ASM_SMT_TAC[DIO_JOIN_INL_INR]);;

let sdm_pointwise =
  [SUBSET; SDM_FORALL_JOIN; IN_ELIM_THM; DIO_JOIN_EQ; GSYM CONJ_ASSOC];;

(* What the constructions use of a premodel.                                 *)

let SDM_PREMODEL = prove
 (`!(r:A ring) (enc:int->K->A) SQ.
        dio_premodel r enc SQ
        ==> FINITE(:K) /\
            (!m n. enc m = enc n <=> m = n) /\
            (!n k. enc n k IN ring_carrier r) /\
            diophantine r SQ /\
            ?GAM ADG.
               diophantine r GAM /\ diophantine r ADG /\
               (!a. a IN GAM <=> ?n. a = enc n) /\
               (!a b c. dio_join (dio_join a b) c IN ADG <=>
                        ?m n. a = enc m /\ b = enc n /\ c = enc(m + n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dio_premodel] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_SMT_TAC[DIOPHANTINE_IMP_CARRIER];
    ASM_SMT_TAC[DIO_JOIN_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Tactics. SDM_ELIM_TAC substitutes the assumptions x = t with x a          *)
(* variable, turns the equations enc m = enc n into m = n, and substitutes   *)
(* again. SDM_DIOPH_TAC proves that {z | z in R^V /\ ?b1 ... bn. P} is       *)
(* diophantine when P is a conjunction of memberships of tuples of           *)
(* coordinates of z, b1, ..., bn in sets that are diophantine by assumption. *)
(* ------------------------------------------------------------------------- *)

let SDM_SUBST_VAR_TAC th =
  let l,r = dest_eq(concl th) in
  if is_var l && not(vfree_in l r) then SUBST_ALL_TAC th
  else if is_var r && not(vfree_in r l) then SUBST_ALL_TAC(SYM th)
  else failwith "SDM_SUBST_VAR_TAC";;

let (SDM_ELIM_TAC:tactic) =
  let pat = `!m n. (enc:int->K->A) m = enc n <=> m = n` in
  fun (asl,w as gl) ->
    let inj = snd(find (fun (_,th) -> can (term_match [] pat) (concl th))
                       asl) in
    (REPEAT(FIRST_X_ASSUM SDM_SUBST_VAR_TAC) THEN
     RULE_ASSUM_TAC(REWRITE_RULE[inj]) THEN REWRITE_TAC[inj] THEN
     REPEAT(FIRST_X_ASSUM SDM_SUBST_VAR_TAC)) gl;;

let SDM_INT_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && type_of(lhs(concl th)) = `:int`))) THEN
  INT_ARITH_TAC;;

let SDM_ATOM_TAC =
  FIRST
   [MATCH_MP_TAC DIOPHANTINE_REINDEX_JOIN3 THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC DIOPHANTINE_REINDEX_JOIN THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC DIOPHANTINE_REINDEX THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC DIOPHANTINE_EQ_AT THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC DIOPHANTINE_CONST_AT THEN ASM_REWRITE_TAC[]];;

let SDM_DIOPH_TAC =
  REPEAT(MATCH_MP_TAC SDM_EXISTS_POINT THEN
         CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
         REWRITE_TAC[]) THEN
  REPEAT(MATCH_MP_TAC SDM_AND THEN CONJ_TAC) THEN
  SDM_ATOM_TAC;;

(* For a goal p ==> q: from p, the consequents of the assumptions p ==> r    *)
(* labelled l ^ s (l in labs), each labelled l.                              *)

let SDM_IMP_TAC s labs =
  DISCH_THEN(fun th -> MAP_EVERY (fun l ->
    REMOVE_THEN (l ^ s) (fun imp -> LABEL_TAC l (MATCH_MP imp th))) labs);;

(* ------------------------------------------------------------------------- *)
(* Multiplication from squaring: 2 m n = (m + n)^2 - m^2 - n^2.              *)
(* ------------------------------------------------------------------------- *)

(* With s = m + n: c = m n iff s^2 = (m^2 + n^2) + (c + c). The set M asks   *)
(* for tuples s, s2, a2, b2, u, d with (m,n,s), (a2,b2,u), (c,c,d), (u,d,s2) *)
(* in the graph of addition and (s,s2), (m,a2), (n,b2) in SQ.                *)

let DIO_PREMODEL_MUL = prove
 (`!(r:A ring) (enc:int->K->A) SQ.
        dio_premodel r enc SQ
        ==> ?M. diophantine r M /\
                (SQ SUBSET {a | ?n. a = dio_join (enc n) (enc(n pow 2))}
                 ==> M SUBSET
                     {a:((K+K)+K)->A |
                        ?m n. a = dio_join (dio_join (enc m) (enc n))
                                           (enc(m * n))}) /\
                ({a | ?n. a = dio_join (enc n) (enc(n pow 2))} SUBSET SQ
                 ==> {a:((K+K)+K)->A |
                        ?m n. a = dio_join (dio_join (enc m) (enc n))
                                           (enc(m * n))} SUBSET M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SDM_PREMODEL) THEN
  REWRITE_TAC sdm_pointwise THEN
  EXISTS_TAC
   `{z:((K+K)+K)->A |
      (!v. z v IN ring_carrier r) /\
      ?s:K->A. (!k. s k IN ring_carrier r) /\
      ?s2:K->A. (!k. s2 k IN ring_carrier r) /\
      ?a2:K->A. (!k. a2 k IN ring_carrier r) /\
      ?b2:K->A. (!k. b2 k IN ring_carrier r) /\
      ?u:K->A. (!k. u k IN ring_carrier r) /\
      ?d:K->A. (!k. d k IN ring_carrier r) /\
      dio_join (dio_join (\k. z(INL(INL k))) (\k. z(INL(INR k)))) s IN ADG /\
      dio_join s s2 IN SQ /\
      dio_join (\k. z(INL(INL k))) a2 IN SQ /\
      dio_join (\k. z(INL(INR k))) b2 IN SQ /\
      dio_join (dio_join a2 b2) u IN ADG /\
      dio_join (dio_join (\k. z(INR k)) (\k. z(INR k))) d IN ADG /\
      dio_join (dio_join u d) s2 IN (ADG:(((K+K)+K)->A)->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [SDM_DIOPH_TAC;
    DISCH_THEN(LABEL_TAC "snd") THEN REPEAT GEN_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; dio_join; ETA_AX] THEN STRIP_TAC THEN
    USE_THEN "snd" (fun th ->
      REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th))) THEN
    SDM_ELIM_TAC THEN REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
    SDM_INT_TAC;
    DISCH_THEN(fun th -> ASSUME_TAC(MESON[th]
     `!n. dio_join ((enc:int->K->A) n) (enc(n pow 2)) IN
          (SQ:((K+K)->A)->bool)`)) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FORALL_SUM_THM; dio_join; ETA_AX] THEN
    MAP_EVERY (fun t -> EXISTS_TAC t THEN ASM_REWRITE_TAC[])
     [`(enc:int->K->A)(m + n)`; `(enc:int->K->A)((m + n) pow 2)`;
      `(enc:int->K->A)(m pow 2)`; `(enc:int->K->A)(n pow 2)`;
      `(enc:int->K->A)(m pow 2 + n pow 2)`;
      `(enc:int->K->A)(m * n + m * n)`] THEN
    REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The natural numbers (sums of four squares) and the order.                 *)
(* ------------------------------------------------------------------------- *)

(* An integer is a natural number iff it is a sum of four squares.           *)

let DIO_PREMODEL_NONNEG = prove
 (`!(r:A ring) (enc:int->K->A) SQ.
        dio_premodel r enc SQ
        ==> ?M. diophantine r M /\
                (SQ SUBSET {a | ?n. a = dio_join (enc n) (enc(n pow 2))}
                 ==> M SUBSET {a:K->A | ?n:num. a = enc(&n)}) /\
                ({a | ?n. a = dio_join (enc n) (enc(n pow 2))} SUBSET SQ
                 ==> {a:K->A | ?n:num. a = enc(&n)} SUBSET M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SDM_PREMODEL) THEN
  REWRITE_TAC sdm_pointwise THEN
  EXISTS_TAC
   `{z:K->A |
      (!v. z v IN ring_carrier r) /\
      ?x0:K->A. (!k. x0 k IN ring_carrier r) /\
      ?x1:K->A. (!k. x1 k IN ring_carrier r) /\
      ?x2:K->A. (!k. x2 k IN ring_carrier r) /\
      ?x3:K->A. (!k. x3 k IN ring_carrier r) /\
      ?y0:K->A. (!k. y0 k IN ring_carrier r) /\
      ?y1:K->A. (!k. y1 k IN ring_carrier r) /\
      ?y2:K->A. (!k. y2 k IN ring_carrier r) /\
      ?y3:K->A. (!k. y3 k IN ring_carrier r) /\
      ?s1:K->A. (!k. s1 k IN ring_carrier r) /\
      ?s2:K->A. (!k. s2 k IN ring_carrier r) /\
      dio_join x0 y0 IN SQ /\ dio_join x1 y1 IN SQ /\
      dio_join x2 y2 IN SQ /\ dio_join x3 y3 IN SQ /\
      dio_join (dio_join y0 y1) s1 IN ADG /\
      dio_join (dio_join s1 y2) s2 IN ADG /\
      dio_join (dio_join s2 y3) (\k. z k) IN
      (ADG:(((K+K)+K)->A)->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [SDM_DIOPH_TAC;
    DISCH_THEN(LABEL_TAC "snd") THEN X_GEN_TAC `a:K->A` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; ETA_AX] THEN STRIP_TAC THEN
    USE_THEN "snd" (fun th ->
      REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th))) THEN
    SDM_ELIM_TAC THEN ASM_SMT_TAC[INT_OF_NUM_EXISTS; INT_POW_2; INT_LE_ADD;
      INT_LE_SQUARE];
    DISCH_THEN(fun th -> ASSUME_TAC(MESON[th]
     `!n. dio_join ((enc:int->K->A) n) (enc(n pow 2)) IN
          (SQ:((K+K)->A)->bool)`)) THEN
    X_GEN_TAC `a:K->A` THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
    MP_TAC(SPEC `&n:int` INT_FOUR_SQUARES) THEN REWRITE_TAC[INT_POS] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:int` (X_CHOOSE_THEN `x:int`
     (X_CHOOSE_THEN `y:int` (X_CHOOSE_THEN `z:int` ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; ETA_AX] THEN
    MAP_EVERY (fun t -> EXISTS_TAC t THEN ASM_REWRITE_TAC[])
     [`(enc:int->K->A) w`; `(enc:int->K->A) x`; `(enc:int->K->A) y`;
      `(enc:int->K->A) z`; `(enc:int->K->A)(w pow 2)`;
      `(enc:int->K->A)(x pow 2)`; `(enc:int->K->A)(y pow 2)`;
      `(enc:int->K->A)(z pow 2)`; `(enc:int->K->A)(w pow 2 + x pow 2)`;
      `(enc:int->K->A)((w pow 2 + x pow 2) + y pow 2)`] THEN
    REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN INT_ARITH_TAC]);;

(* m <= n iff n - m is a natural number.                                     *)

let DIO_PREMODEL_LE = prove
 (`!(r:A ring) (enc:int->K->A) SQ.
        dio_premodel r enc SQ
        ==> ?M. diophantine r M /\
                (SQ SUBSET {a | ?n. a = dio_join (enc n) (enc(n pow 2))}
                 ==> M SUBSET
                     {a:(K+K)->A |
                        ?m n. m <= n /\ a = dio_join (enc m) (enc n)}) /\
                ({a | ?n. a = dio_join (enc n) (enc(n pow 2))} SUBSET SQ
                 ==> {a:(K+K)->A |
                        ?m n. m <= n /\ a = dio_join (enc m) (enc n)}
                     SUBSET M)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SDM_PREMODEL) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `NN:(K->A)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "nnsnd") (LABEL_TAC "nncmp"))) o
   REWRITE_RULE sdm_pointwise o MATCH_MP DIO_PREMODEL_NONNEG) THEN
  REWRITE_TAC sdm_pointwise THEN
  EXISTS_TAC
   `{z:(K+K)->A |
      (!v. z v IN ring_carrier r) /\
      ?d:K->A. (!k. d k IN ring_carrier r) /\
               d IN NN /\
               dio_join (dio_join (\k. z(INL k)) d) (\k. z(INR k)) IN
               (ADG:(((K+K)+K)->A)->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [SDM_DIOPH_TAC;
    SDM_IMP_TAC "snd" ["nn"] THEN
    REPEAT GEN_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; dio_join; ETA_AX] THEN STRIP_TAC THEN
    USE_THEN "nn" (fun th ->
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    SDM_ELIM_TAC THEN
    ASM_SMT_TAC[];
    SDM_IMP_TAC "cmp" ["nn"] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FORALL_SUM_THM; dio_join; ETA_AX] THEN
    EXISTS_TAC `(enc:int->K->A)(n - m)` THEN ASM_SMT_TAC[INT_OF_NUM_EXISTS;
      INT_SUB_LE]]);;

(* For a term t there is a diophantine set E of pairs (b,c), b a tuple and c *)
(* a family of tuples, such that whenever the members c(j,_) for the         *)
(* variables j of t are the tuples enc(u j), the pair (b,c) is in E only for *)
(* b = enc(nval u t) (if SQ is contained in the graph of squaring), and is   *)
(* in E for that b (if SQ contains the graph). By induction on t, with one   *)
(* projected tuple for each subterm; binop_tac S is the case of a sum or a   *)
(* product, S the graph of addition or of multiplication on the tuples.      *)

let SDM_NTERM =
  let binop_tac S =
    MAP_EVERY X_GEN_TAC [`s:nterm`; `t:nterm`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `Es:((K+num#K)->A)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "essnd") (LABEL_TAC "escmp"))))
     (X_CHOOSE_THEN `Et:((K+num#K)->A)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "etsnd") (LABEL_TAC "etcmp"))))) THEN
    EXISTS_TAC(vsubst [S,`S:(((K+K)+K)->A)->bool`]
     `{z:(K+num#K)->A |
        (!v. z v IN ring_carrier r) /\
        ?b1:K->A. (!k. b1 k IN ring_carrier r) /\
        ?b2:K->A. (!k. b2 k IN ring_carrier r) /\
        dio_join b1 (\w. z(INR w)) IN Es /\
        dio_join b2 (\w. z(INR w)) IN Et /\
        dio_join (dio_join b1 b2) (\k. z(INL k)) IN
        (S:(((K+K)+K)->A)->bool)}`) THEN
    REPEAT CONJ_TAC THENL
     [SDM_DIOPH_TAC;
      SDM_IMP_TAC "snd" ["es"; "et"; "mu"] THEN
      REPEAT GEN_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; dio_join; ETA_AX] THEN STRIP_TAC THEN
      ASM_SMT_TAC[INT_OF_NUM_MUL];
      SDM_IMP_TAC "cmp" ["es"; "et"; "mu"] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; FORALL_SUM_THM; dio_join; ETA_AX] THEN
      EXISTS_TAC `(enc:int->K->A)(&(nval u s))` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `(enc:int->K->A)(&(nval u t))` THEN
      ASM_SMT_TAC[INT_OF_NUM_MUL]] in
  prove
 (`!(r:A ring) (enc:int->K->A) SQ.
        dio_premodel r enc SQ
        ==> !t. ?E:((K+num#K)->A)->bool.
                  diophantine r E /\
                  ((!a b. dio_join a b IN SQ
                          ==> ?n. a = enc n /\ b = enc(n pow 2))
                   ==> !u b c. (!w. c w IN ring_carrier r) /\
                               (!j k. j IN sna_vars t
                                      ==> c(j,k) = enc (&(u j)) k) /\
                               dio_join b c IN E
                               ==> b = enc(&(nval u t))) /\
                  ((!a b. (?n. a = enc n /\ b = enc(n pow 2))
                          ==> dio_join a b IN SQ)
                   ==> !u c. (!w. c w IN ring_carrier r) /\
                             (!j k. j IN sna_vars t
                                    ==> c(j,k) = enc (&(u j)) k)
                             ==> dio_join (enc(&(nval u t))) c IN E)`,

  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SDM_PREMODEL) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `MU:(((K+K)+K)->A)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "musnd") (LABEL_TAC "mucmp"))) o
   REWRITE_RULE sdm_pointwise o MATCH_MP DIO_PREMODEL_MUL) THEN
  MATCH_MP_TAC nterm_INDUCT THEN
  REWRITE_TAC[sna_vars; nval; IN_SING; NOT_IN_EMPTY; IN_UNION] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN
    EXISTS_TAC
     `{z:(K+num#K)->A | (!v. z v IN ring_carrier r) /\
                        (\k. z(INL k)) = (\k. z(INR(i,k)))}` THEN
    REWRITE_TAC[RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
    REPEAT CONJ_TAC THENL
     [SDM_ATOM_TAC;
      ASM_SIMP_TAC[IN_ELIM_THM; dio_join; ETA_AX];
      ASM_SIMP_TAC[IN_ELIM_THM; FORALL_SUM_THM; dio_join]];
    X_GEN_TAC `n:num` THEN
    EXISTS_TAC
     `{z:(K+num#K)->A | (!v. z v IN ring_carrier r) /\
                        (\k. z(INL k)) = (enc:int->K->A)(&n)}` THEN
    REPEAT CONJ_TAC THENL
     [SDM_ATOM_TAC;
      ASM_SIMP_TAC[IN_ELIM_THM; dio_join; ETA_AX];
      ASM_SIMP_TAC[IN_ELIM_THM; FORALL_SUM_THM; dio_join; ETA_AX]];
    binop_tac `ADG:(((K+K)+K)->A)->bool`;
    binop_tac `MU:(((K+K)+K)->A)->bool`]);;

(* ------------------------------------------------------------------------- *)
(* Transfer of the diophantine sets of natural numbers of mrdp.ml.           *)
(* ------------------------------------------------------------------------- *)

let SDM_MERGE_SPLIT = prove
 (`!u:num->A. sna_merge (\i. u(2 * i)) (\i. u(2 * i + 1)) = u`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST1_TAC)
   (REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS; ADD1]
     (SPEC `i:num` EVEN_OR_ODD)) THEN
  REWRITE_TAC[SNA_MERGE_EVEN; SNA_MERGE_ODD]);;

(* A diophantine set s of assignments is the set of all v with               *)
(* nval (sna_merge v w) p = nval (sna_merge v w) q for some w, for two terms *)
(* p and q (SNA_NDIOPHANTINE). The set asked for consists of the families a  *)
(* for which there are a family c of tuples, whose members with index below  *)
(* a bound for the variables of p and q represent natural numbers, with      *)
(* a(i,_) = c(2 i,_) for i < N, and one tuple b with (b,c) in the sets of    *)
(* SDM_NTERM for p and for q.                                                *)

let DIO_PREMODEL_NDIOPHANTINE = prove
 (`!(r:A ring) (enc:int->K->A) SQ s N.
        dio_premodel r enc SQ /\ ndiophantine s
        ==> ?M. diophantine r M /\
                (SQ SUBSET {a | ?n. a = dio_join (enc n) (enc(n pow 2))}
                 ==> M SUBSET
                     {a:num#K->A |
                        (!i k. a(i,k) IN ring_carrier r) /\
                        ?v. v IN s /\
                            !i k. i < N ==> a(i,k) = enc (&(v i)) k}) /\
                ({a | ?n. a = dio_join (enc n) (enc(n pow 2))} SUBSET SQ
                 ==> {a:num#K->A |
                        (!i k. a(i,k) IN ring_carrier r) /\
                        ?v. v IN s /\
                            !i k. i < N ==> a(i,k) = enc (&(v i)) k}
                     SUBSET M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SNA_NDIOPHANTINE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `p:nterm` (X_CHOOSE_THEN `q:nterm` (LABEL_TAC "s")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SDM_PREMODEL) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `NN:(K->A)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "nnsnd") (LABEL_TAC "nncmp"))) o
   REWRITE_RULE sdm_pointwise o MATCH_MP DIO_PREMODEL_NONNEG) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Ep:((K+num#K)->A)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "epsnd") (LABEL_TAC "epcmp"))) o
   SPEC `p:nterm` o MATCH_MP SDM_NTERM) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Eq:((K+num#K)->A)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "eqsnd") (LABEL_TAC "eqcmp"))) o
   SPEC `q:nterm` o MATCH_MP SDM_NTERM) THEN
  SUBGOAL_THEN
   `?M. 2 * N <= M /\
        (!j. j IN sna_vars p ==> j < M) /\ (!j. j IN sna_vars q ==> j < M)`
   (X_CHOOSE_THEN `M:num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "mp") (LABEL_TAC "mq"))))
  THENL
   [MP_TAC(ISPEC `sna_vars p UNION sna_vars q` num_FINITE) THEN
    REWRITE_TAC[FINITE_UNION; SNA_VARS_FINITE; IN_UNION] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN EXISTS_TAC `m + 1 + 2 * N` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC sdm_pointwise THEN
  EXISTS_TAC
   `{a:num#K->A |
      (!w. a w IN ring_carrier r) /\
      ?c:num#K->A.
         (!w. c w IN ring_carrier r) /\
         (!j. j < M ==> (\k. c(j,k)) IN NN) /\
         (!i. i < N ==> (\k. a(i,k)) = (\k. c(2 * i,k))) /\
         ?b:K->A. (!k. b k IN ring_carrier r) /\
                  dio_join b c IN Ep /\
                  dio_join b c IN (Eq:((K+num#K)->A)->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SDM_EXISTS THEN
    CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC SDM_INJ_PAIR THEN FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC SDM_AND THEN CONJ_TAC THENL
     [MATCH_MP_TAC SDM_FORALL_LT THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SDM_ATOM_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC SDM_AND THEN CONJ_TAC THENL
     [MATCH_MP_TAC SDM_FORALL_LT THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SDM_ATOM_TAC;
      SDM_DIOPH_TAC];
    SDM_IMP_TAC "snd" ["nn"; "ep"; "eq"] THEN
    X_GEN_TAC `a:num#K->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ca")
     (X_CHOOSE_THEN `c:num#K->A` (CONJUNCTS_THEN2 (LABEL_TAC "cc")
       (CONJUNCTS_THEN2 (LABEL_TAC "cn") (CONJUNCTS_THEN2 (LABEL_TAC "ac")
         (X_CHOOSE_THEN `b:K->A` STRIP_ASSUME_TAC)))))) THEN
    SUBGOAL_THEN
     `!j. j < M
          ==> ?n:num. (\k. (c:num#K->A)(j,k)) = (enc:int->K->A)(&n)`
    MP_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; FUN_EQ_THM;
                  RIGHT_IMP_FORALL_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:num->num` (LABEL_TAC "u"))] THEN
    SUBGOAL_THEN
     `(enc:int->K->A)(&(nval u p)) = enc(&(nval u q))`
    MP_TAC THENL
     [ASM_SMT_TAC[];
      ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_TAC] THEN
    EXISTS_TAC `\i. (u:num->num)(2 * i)` THEN CONJ_TAC THENL
     [EXISTS_TAC `\i. (u:num->num)(2 * i + 1)` THEN
      ASM_REWRITE_TAC[SDM_MERGE_SPLIT];
      ASM_SMT_TAC[]];
    SDM_IMP_TAC "cmp" ["nn"; "ep"; "eq"] THEN
    X_GEN_TAC `a:num#K->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ca")
     (X_CHOOSE_THEN `v:num->num`
       (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "av")))) THEN
    USE_THEN "s" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->num` (LABEL_TAC "pq")) THEN
    ABBREV_TAC `u:num->num = sna_merge v w` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [USE_THEN "ca" (fun th -> REWRITE_TAC[FORALL_PAIR_THM; th]); ALL_TAC] THEN
    EXISTS_TAC `\w:num#K. (enc:int->K->A)(&((u:num->num)(FST w))) (SND w)` THEN
    REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      ASM_SMT_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `k:K` THEN
      USE_THEN "av" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < N`)]) THEN
      EXPAND_TAC "u" THEN REWRITE_TAC[SNA_MERGE_EVEN];
      EXISTS_TAC `(enc:int->K->A)(&(nval u p))` THEN ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Exponentiation with a fixed base.                                         *)
(* ------------------------------------------------------------------------- *)

(* The set of all v with p^(v 0) = v 1 is diophantine (NDIOPHANTINE_EXP and  *)
(* a substitution); the two tuples of a pair are the members 0 and 1 of a    *)
(* family.                                                                   *)

let DIO_PREMODEL_EXP = prove
 (`!(r:A ring) (enc:int->K->A) SQ p.
        dio_premodel r enc SQ
        ==> ?M. diophantine r M /\
                (SQ SUBSET {a | ?n. a = dio_join (enc n) (enc(n pow 2))}
                 ==> M SUBSET
                     {a:(K+K)->A |
                        ?m:num. a = dio_join (enc(&m)) (enc(&(p EXP m)))}) /\
                ({a | ?n. a = dio_join (enc n) (enc(n pow 2))} SUBSET SQ
                 ==> {a:(K+K)->A |
                        ?m:num. a = dio_join (enc(&m)) (enc(&(p EXP m)))}
                     SUBSET M)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SDM_PREMODEL) THEN
  MP_TAC(ISPECL [`r:A ring`; `enc:int->K->A`; `SQ:((K+K)->A)->bool`;
                 `{v:num->num | p EXP (v 0) = v 1}`; `2`]
    DIO_PREMODEL_NDIOPHANTINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`{v:num->num | v 0 EXP v 1 = v 2}`;
      `\i. if i = 0 then Nconst p else if i = 1 then Nvar 0 else Nvar 1`]
     NDIOPHANTINE_SUBST) THEN
    REWRITE_TAC[NDIOPHANTINE_EXP; IN_ELIM_THM; ARITH_EQ; nval];
    ALL_TAC] THEN
  REWRITE_TAC sdm_pointwise THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(num#K->A)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dsnd") (LABEL_TAC "dcmp")))) THEN
  EXISTS_TAC
   `{a:(K+K)->A |
      (!v. a v IN ring_carrier r) /\
      (\w:num#K. a(if FST w = 0 then INL(SND w) else INR(SND w))) IN D}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DIOPHANTINE_REINDEX THEN FIRST_ASSUM ACCEPT_TAC;
    SDM_IMP_TAC "snd" ["d"] THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> USE_THEN "d" (fun d ->
      MP_TAC(MATCH_MP d (CONJUNCT2 th)))) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num->num`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "v")) o CONJUNCT2) THEN
    EXISTS_TAC `(v:num->num) 0` THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
    USE_THEN "v" (MP_TAC o SPEC `1`) THEN
    USE_THEN "v" (MP_TAC o SPEC `0`) THEN
    SIMP_TAC[ARITH; dio_join];
    SDM_IMP_TAC "cmp" ["d"] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN SUBST1_TAC)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FORALL_SUM_THM; dio_join] THEN
    USE_THEN "d" MATCH_MP_TAC THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[dio_join];
      EXISTS_TAC `\i:num. if i = 0 then m else p EXP m` THEN
      ASM_SMT_TAC[dio_join]]]);;

(* ------------------------------------------------------------------------- *)
(* The case of a model: SQ is the graph of squaring.                         *)
(* ------------------------------------------------------------------------- *)

(* For a model both inclusions hold, so M is the target.                     *)

let SDM_SANDWICH = prove
 (`!(r:A ring) (X:(V->A)->bool).
        (?M. diophantine r M /\ M SUBSET X /\ X SUBSET M)
        ==> diophantine r X`,
  MESON_TAC[SUBSET_ANTISYM]);;

let DIO_MODEL_MUL = prove
 (`!(r:A ring) (enc:int->K->A).
        dio_model r enc
        ==> diophantine r
             {a:((K+K)+K)->A |
                ?m n. a = dio_join (dio_join (enc m) (enc n)) (enc(m * n))}`,
  ASM_SMT_TAC[DIO_MODEL_PREMODEL; DIO_PREMODEL_MUL; SDM_SANDWICH]);;

(* ------------------------------------------------------------------------- *)
(* From a model to the integers themselves.                                  *)
(* ------------------------------------------------------------------------- *)

(* For a diophantine relation between an element b of the ring and a tuple,  *)
(* the set S of all b that are related to enc n for some n is diophantine.   *)
(* It is contained in the image of Z if b is related to enc n only for b the *)
(* integer n, and it contains that image if the integer n is related to      *)
(* enc n for every n.                                                        *)

let INTEGERS_DIOPHANTINE_OF_RELATION = prove
 (`!(r:A ring) (enc:int->K->A) (R:((1+K)->A)->bool).
        FINITE(:K) /\
        diophantine r {a:K->A | ?n. a = enc n} /\
        diophantine r R
        ==> ?S. diophantine r S /\
                ((!b n. dio_join (\u:1. b) (enc n) IN R
                        ==> b = ring_of_int r n)
                 ==> S SUBSET {a:1->A | ?n. a one = ring_of_int r n}) /\
                ((!n. dio_join (\u:1. ring_of_int r n) (enc n) IN R)
                 ==> {a:1->A | ?n. a one = ring_of_int r n} SUBSET S)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{a:1->A | (!v. a v IN ring_carrier r) /\
              ?c:K->A. (!k. c k IN ring_carrier r) /\
                       c IN {a:K->A | ?n. a = (enc:int->K->A) n} /\
                       dio_join a c IN (R:((1+K)->A)->bool)}` THEN
  CONJ_TAC THENL [SDM_DIOPH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THEN
  DISCH_THEN(LABEL_TAC "R") THEN X_GEN_TAC `a:1->A` THEN
  (SUBGOAL_THEN `(a:1->A) = (\u. a one)` SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]; REWRITE_TAC[]]) THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
    ASM_SIMP_TAC[RING_OF_INT] THEN
    ASM_SMT_TAC[DIOPHANTINE_IMP_CARRIER]]);;

let SDM_INTEGER = prove
 (`{a:1->real | integer(a one)} = {a:1->real | ?n. a one = real_of_int n}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[int_tybij]);;

let RATIONAL_INTEGERS_DIOPHANTINE_OF_RELATION = prove
 (`!(enc:int->K->real) (R:((1+K)->real)->bool).
        FINITE(:K) /\
        diophantine rational_field {a:K->real | ?n. a = enc n} /\
        diophantine rational_field R
        ==> ?S. diophantine rational_field S /\
                ((!b n. dio_join (\u:1. b) (enc n) IN R
                        ==> b = real_of_int n)
                 ==> S SUBSET {a:1->real | integer(a one)}) /\
                ((!n. dio_join (\u:1. real_of_int n) (enc n) IN R)
                 ==> {a:1->real | integer(a one)} SUBSET S)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP INTEGERS_DIOPHANTINE_OF_RELATION) THEN
  REWRITE_TAC[RATIONAL_FIELD_OF_INT; SDM_INTEGER]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_diomodel_iface;;
type_invention_error := ellport_diomodel_tie;;
