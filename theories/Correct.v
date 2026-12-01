(** 翻訳の正しさ (前向きシミュレーション) の主張。

    式の正常終了の保存と、整数・有限データ・関数呼び出しの観測結果の保存は証明済み。
    プログラム全体の定理は [Admitted] (未証明) のままであり、
    印字後の実際の Python の実行まで保証するものではない。 *)
From Stdlib Require Import String ZArith List Lia.
From PyCert Require Import Common Python PythonSem.
From RocqPython Require Import MiniML MiniMLSem Translate.
Import ListNotations.

(** * 値・環境の対応関係

    関数 (クロージャ) は、「関数として同じ振る舞いをする」という論理関係ではなく、
    翻訳関係 (本体が翻訳の結果であり、環境が対応している) で定義する。
    論理関係は、帰納型の負の位置に現れて定義できないため。

    Python の変数名は、束縛の入れ子の深さで決まる ([Translate.v])。 *)

Inductive value_relation : ml_val -> pval -> Prop :=
| VR_cons g vs pvs :
    values_relation vs pvs -> value_relation (VCons g vs) (PyVTuple (PyVStr g :: pvs))
| VR_uint n :
    value_relation (VUint n) (PyVInt n)
| VR_dummy :
    value_relation VDummy PyVNone
| VR_clos env body py_env :
    environment_relation env py_env ->
    value_relation (VClos env body)
      (PyVClos py_env (PyLocal (nesting_depth env))
         (translate_aux (S (nesting_depth env)) body))
| VR_fix env defs i py_env fs :
    environment_relation env py_env ->
    translate_aux (nesting_depth env) (MLfix i defs) = PyLetRec fs i ->
    value_relation (VFix env defs i) (PyVRec py_env fs i)

with values_relation : list ml_val -> list pval -> Prop :=
| VsR_nil : values_relation [] []
| VsR_cons v pv vs pvs :
    value_relation v pv -> values_relation vs pvs ->
    values_relation (v :: vs) (pv :: pvs)

(** [environment_relation ml_env py_env]: MiniML の環境 [ml_env] (局所とグローバル) が、
    Python の環境 [py_env] に対応する。局所環境の、古い方から [k] 番目 ([k = 0, 1, ...]) の値は、
    Python の変数 [v(k)] の値に、各グローバル [g] は、変数 [PyGlobal g] の値に対応する。 *)
with environment_relation : environment -> penv -> Prop :=
| ER ml_env py_env :
    locals_relation (locals_of ml_env) py_env ->
    globals_relation (globals_of ml_env) py_env ->
    environment_relation ml_env py_env

(** 局所環境: 先頭の値は、それより古い値の数 ([length vs]) を番号とする変数 *)
with locals_relation : list ml_val -> penv -> Prop :=
| LR_nil py_env : locals_relation [] py_env
| LR_cons v vs py_env pv :
    plookup (PyLocal (length vs)) py_env = Some pv -> value_relation v pv ->
    locals_relation vs py_env ->
    locals_relation (v :: vs) py_env

with globals_relation : genv -> penv -> Prop :=
| GR G py_env :
    (forall g v, glookup G g = Some v ->
       exists pv, plookup (PyGlobal g) py_env = Some pv /\ value_relation v pv) ->
    globals_relation G py_env.

(** 評価結果の対応 (成功なら値が対応し、例外なら同じメッセージ) *)
Definition result_relation (ml_result : result ml_val) (py_result : result pval) : Prop :=
  match ml_result, py_result with
  | Ok v, Ok pv => value_relation v pv
  | Error m, Error m' => m = m'
  | _, _ => False
  end.

(** * 式の翻訳の正しさ *)

(** 対応する局所環境では、添字検索と名前検索の結果が対応する。
    局所変数が d 個あるとき、MiniML の添字 n は Python の名前 v(d - n) に移る。
    Python 環境に余分な束縛があっても、検索で得られる値の対応を保証する。 *)
Lemma locals_relation_lookup vs py_env n v :
  locals_relation vs py_env ->
  0 < n -> nth_error vs (pred n) = Some v ->
  exists pv, plookup (PyLocal (length vs - n)) py_env = Some pv /\
             value_relation v pv.
Proof.
  intros Hlocals; revert n v.
  induction Hlocals as [py_env | w ws py_env pw Hlookup Hvalue Htail IH];
    intros n v Hpos Hnth.
  - destruct n as [|[|n]]; cbn in *; try discriminate; lia.
  - destruct n as [|[|n]]; [lia | |].
    + cbn in Hnth; injection Hnth as Heq; subst v.
      cbn [length Nat.sub]; rewrite Nat.sub_0_r.
      exists pw; split; assumption.
    + change (exists pv,
        plookup (PyLocal (length ws - S n)) py_env = Some pv /\ value_relation v pv).
      apply IH; [lia | exact Hnth].
Qed.

(** 対応する値を新しく束縛すると、環境の対応が保たれる。
    MiniML では局所環境の先頭に値を追加し、Python では現在の深さ d に対応する
    名前 vd を束縛する。関数の引数と let の値の束縛に共通して使う。 *)
Lemma environment_relation_push ml_env py_env v pv :
  environment_relation ml_env py_env -> value_relation v pv ->
  environment_relation (push v ml_env)
    ((PyLocal (nesting_depth ml_env), pv) :: py_env).
Proof.
  intros Henv Hvalue.
  inversion Henv as [env pe Hlocals Hglobals]; subst.
  unfold nesting_depth.
  assert (Hfresh : forall vs pe,
    locals_relation vs pe -> length vs <= length (locals_of ml_env) ->
    locals_relation vs ((PyLocal (length (locals_of ml_env)), pv) :: pe)).
  { intros vs pe Hlocals'.
    induction Hlocals' as [pe | w ws pe pw Hlookup Hw Htail IH]; intros Hbound.
    - constructor.
    - econstructor; [| exact Hw | apply IH; cbn in Hbound; lia].
      cbn [plookup pident_eqb].
      assert (Hneq : Nat.eqb (length ws) (length (locals_of ml_env)) = false)
        by (apply Nat.eqb_neq; cbn in Hbound; lia).
      rewrite Hneq; exact Hlookup. }
  constructor; cbn [push locals_of globals_of].
  - econstructor.
    + cbn [plookup pident_eqb]; rewrite Nat.eqb_refl; reflexivity.
    + exact Hvalue.
    + apply Hfresh; [exact Hlocals | lia].
  - inversion Hglobals as [G pe Hlookup]; subst.
    constructor; intros g w Hg.
    destruct (Hlookup g w Hg) as [pw [Hpw Hw]].
    exists pw; split; [exact Hpw | exact Hw].
Qed.

(** 分岐列の探索は、選んだ本体と必要なフィールド束縛まで進む。
    束縛値はワイルドカードなら空、通常の分岐ならフィールドの逆順である。
    選択後の式の評価を仮定し、分岐探索と対象式の評価だけを扱う。 *)
Lemma translate_case_select depth py_env scrut brs g vs pvs benv body :
  find_branch g vs brs = Some (benv, body) ->
  pyevaluate py_env (translate_aux depth scrut)
    (Ok (PyVTuple (PyVStr g :: pvs))) ->
  (benv = [] \/ benv = rev vs) /\
  forall r,
    pyevaluate ((PyLocal depth, PyVTuple (PyVStr g :: pvs)) :: py_env)
      (bind_fields (PyLocal depth) (map PyLocal (seq depth (length benv)))
        (translate_aux (depth + length benv) body)) r ->
    pyevaluate py_env (translate_aux depth (MLcase scrut brs)) r.
Proof.
  intros Hbranch Hscrut.
  set (case_env := (PyLocal depth, PyVTuple (PyVStr g :: pvs)) :: py_env).
  set (chain := fix go (bs : list ml_branch) : pyexpr :=
    match bs with
    | [] => py_raise "match failure"%string
    | (ids, p, b) :: rest =>
        match p with
        | Pusual tag =>
            PyIfExp
              (PyCompare (PySubscript (PyName (PyLocal depth)) (PyInt 0)) PyEq (PyStr tag))
              (bind_fields (PyLocal depth) (map PyLocal (seq depth (length ids)))
                (translate_aux (depth + length ids) b)) (go rest)
        | Pwild => translate_aux depth b
        end
    end).
  assert (Htag : forall tag, pyevaluate case_env
    (PyCompare (PySubscript (PyName (PyLocal depth)) (PyInt 0)) PyEq (PyStr tag))
    (Ok (PyVBool (String.eqb g tag)))).
  { intros tag; apply pyeval_compare_eq; [| apply pyeval_str].
    eapply pyeval_subscript_ok.
    - apply pyeval_name; unfold case_env; cbn [plookup pident_eqb].
      rewrite Nat.eqb_refl; reflexivity.
    - apply pyeval_int.
    - lia.
    - reflexivity. }
  assert (Hchain : forall bs bound b, find_branch g vs bs = Some (bound, b) ->
    (bound = [] \/ bound = rev vs) /\
    forall r, pyevaluate case_env
      (bind_fields (PyLocal depth) (map PyLocal (seq depth (length bound)))
        (translate_aux (depth + length bound) b)) r ->
      pyevaluate case_env (chain bs) r).
  { induction bs as [|[[ids pat] b] rest IH]; intros bound body' Hfind.
    - discriminate.
    - destruct pat as [tag|]; cbn [find_branch] in Hfind.
      + destruct (String.eqb g tag) eqn:Heq.
        * destruct (Nat.eqb (length ids) (length vs)) eqn:Harity; [| discriminate].
          inversion Hfind; subst bound body'.
          split; [right; reflexivity |].
          intros r Hbody.
          apply Nat.eqb_eq in Harity.
          rewrite length_rev, <- Harity in Hbody.
          cbn [chain]; eapply pyeval_ifexp_true; [| exact Hbody].
          rewrite <- Heq; apply Htag.
        * destruct (IH bound body' Hfind) as [Hbound Hrest].
          split; [exact Hbound |].
          intros r Hbody; cbn [chain]; eapply pyeval_ifexp_false.
          -- rewrite <- Heq; apply Htag.
          -- apply Hrest; exact Hbody.
      + inversion Hfind; subst bound body'.
        split; [left; reflexivity |].
        intros r Hbody.
        cbn [length seq map bind_fields lams fold_left] in Hbody.
        rewrite Nat.add_0_r in Hbody.
        exact Hbody. }
  destruct (Hchain brs benv body Hbranch) as [Hbindings Hselected].
  split; [exact Hbindings |].
  intros r Hbody.
  change (pyevaluate py_env
    (PyCall (PyLambda (PyLocal depth) (chain brs)) (translate_aux depth scrut)) r).
  eapply pyeval_call; [apply pyeval_lambda | exact Hscrut |].
  apply pycall_clos; apply Hselected; exact Hbody.
Qed.

(** 選ばれたフィールドを lambda の引数に渡すと、分岐本体に対応する環境が得られる。
    空の束縛はワイルドカードに対応する。対象を保存する一時変数もここで扱い、
    分岐列の探索や本体自身の意味保存は含めない。 *)
Lemma bind_fields_context ml_env py_env g vs pvs benv body :
  environment_relation ml_env py_env -> values_relation vs pvs ->
  (benv = [] \/ benv = rev vs) ->
  let depth := nesting_depth ml_env in
  let body_env := push_all benv ml_env in
  exists py_body_env, environment_relation body_env py_body_env /\
    forall r,
      pyevaluate py_body_env (translate_aux (nesting_depth body_env) body) r ->
      pyevaluate ((PyLocal depth, PyVTuple (PyVStr g :: pvs)) :: py_env)
        (bind_fields (PyLocal depth) (map PyLocal (seq depth (length benv)))
          (translate_aux (depth + length benv) body)) r.
Proof.
  intros Henv Hvalues Hbound; cbn zeta.
  set (depth := nesting_depth ml_env).
  set (case_env := (PyLocal depth, PyVTuple (PyVStr g :: pvs)) :: py_env).
  assert (Hcase : environment_relation ml_env case_env).
  { pose proof (environment_relation_push ml_env py_env (VCons g vs)
      (PyVTuple (PyVStr g :: pvs)) Henv (VR_cons g vs pvs Hvalues)) as Hp.
    inversion Hp as [env pe Hlocals Hglobals]; subst.
    cbn [push locals_of] in Hlocals.
    inversion Hlocals; subst.
    constructor; assumption. }
  destruct Hbound as [-> | ->].
  - replace (push_all [] ml_env) with ml_env by (destruct ml_env; reflexivity).
    exists case_env; split; [exact Hcase |].
    cbn [length seq map bind_fields lams fold_left].
    rewrite Nat.add_0_r; exact (fun r H => H).
  - (* 名前付きの引数列を追加しても、環境の対応は保たれる。 *)
    assert (Hextend : forall vs pvs, values_relation vs pvs -> forall env pe,
      environment_relation env pe ->
      environment_relation (push_all (rev vs) env)
        (rev (combine (map PyLocal (seq (nesting_depth env) (length vs))) pvs) ++ pe)).
    { intros vs' pvs' Hvals; induction Hvals as [|v pv vs' pvs' Hv Hvs IH];
        intros env pe Hrelated.
      - destruct env; exact Hrelated.
      - specialize (IH (push v env)
          ((PyLocal (nesting_depth env), pv) :: pe)
          (environment_relation_push env pe v pv Hrelated Hv)).
        cbn [length seq map combine rev].
        rewrite <- app_assoc; cbn [app].
        replace (push_all (rev vs' ++ [v]) env) with
          (push_all (rev vs') (push v env)).
        + exact IH.
        + destruct env; unfold push_all, push, locals_of, globals_of; cbn.
          rewrite <- app_assoc; reflexivity. }
    (* 評価済みの引数列を、lambda 列に一つずつ渡す。 *)
    assert (Happly : forall xs vals es cenv pf code,
      Forall2 (fun e v => pyevaluate case_env e (Ok v)) es vals ->
      length xs = length vals ->
      (forall r, pyevaluate cenv (lams xs code) r -> pyevaluate case_env pf r) ->
      forall r, pyevaluate (rev (combine xs vals) ++ cenv) code r ->
      pyevaluate case_env (fold_left PyCall es pf) r).
    { intros xs vals es cenv pf code Hargs; revert xs cenv pf.
      induction Hargs as [|e v es vals He Hargs IH];
        intros xs cenv pf Hlength Hhead r Hbody.
      - destruct xs; [| discriminate].
        apply Hhead; exact Hbody.
      - destruct xs as [|x xs]; [discriminate |].
        injection Hlength as Hlength.
        cbn [fold_left].
        eapply IH with (cenv := (x, v) :: cenv).
        + exact Hlength.
        + intros r' Htail; eapply pyeval_call.
          * apply Hhead; apply pyeval_lambda.
          * exact He.
          * apply pycall_clos; exact Htail.
        + cbn [combine rev] in Hbody.
          rewrite <- app_assoc in Hbody; exact Hbody. }
    assert (Hlen : length vs = length pvs).
    { clear Hcase Happly case_env; induction Hvalues; cbn; congruence. }
    (* nth_error による点ごとの評価から、引数列の対応を作る。 *)
    assert (Hpointwise : forall (es : list pyexpr) (vals : list pval),
      length es = length vals ->
      (forall k e v, nth_error es k = Some e -> nth_error vals k = Some v ->
        pyevaluate case_env e (Ok v)) ->
      Forall2 (fun e v => pyevaluate case_env e (Ok v)) es vals).
    { induction es as [|e es IH]; intros vals Hlength Hnth;
        destruct vals as [|v vals]; try discriminate.
      - constructor.
      - constructor.
        + apply (Hnth 0); reflexivity.
        + apply IH; [cbn in Hlength; lia |].
          intros k e' v' He Hv; apply (Hnth (S k)); assumption. }
    assert (Hfields : Forall2 (fun e v => pyevaluate case_env e (Ok v))
      (map (fun k => PySubscript (PyName (PyLocal depth))
        (PyInt (Z.of_nat (S k)))) (seq 0 (length vs))) pvs).
    { apply Hpointwise.
      - rewrite length_map, length_seq; exact Hlen.
      - intros k e v He Hv.
        rewrite nth_error_map, nth_error_seq in He.
        destruct (k <? length vs) eqn:Hk; cbn in He; [| discriminate].
        inversion He; subst e.
        eapply pyeval_subscript_ok.
        + apply pyeval_name; unfold case_env; cbn [plookup pident_eqb].
          rewrite Nat.eqb_refl; reflexivity.
        + apply pyeval_int.
        + lia.
        + change (nth_error (PyVStr g :: pvs) (Z.to_nat (Z.of_nat (S k))) = Some v).
          rewrite Nat2Z.id; exact Hv. }
    exists (rev (combine (map PyLocal (seq depth (length vs))) pvs) ++ case_env).
    split; [apply Hextend; assumption |].
    intros r Hbody.
    assert (Hdepth : nesting_depth (push_all (rev vs) ml_env) = depth + length vs).
    { unfold nesting_depth, push_all, locals_of; rewrite length_app, length_rev.
      unfold depth, nesting_depth, locals_of; lia. }
    rewrite Hdepth in Hbody; rewrite length_rev.
    unfold bind_fields; rewrite length_map, length_seq.
    eapply Happly with (cenv := case_env) (vals := pvs).
    + exact Hfields.
    + rewrite length_map, length_seq; exact Hlen.
    + intros r' H; exact H.
    + exact Hbody.
Qed.

(** match の分岐選択とフィールド束縛が、対応する本体の評価環境を作る。
    対象の評価結果が対応し、MiniML で分岐が選ばれたなら、その分岐の本体に
    対応する Python 環境が存在する。そこで本体を評価した結果は、翻訳した
    match 全体の結果になる。本体自身の意味保存はこの補題には含めず、
    呼び出し側で帰納仮説を適用する。結果 r は正常終了・例外のどちらでもよい。 *)
Lemma translate_case_context ml_env py_env scrut brs g vs pvs benv body :
  environment_relation ml_env py_env -> values_relation vs pvs ->
  find_branch g vs brs = Some (benv, body) ->
  pyevaluate py_env (translate_aux (nesting_depth ml_env) scrut)
    (Ok (PyVTuple (PyVStr g :: pvs))) ->
  let body_env := push_all benv ml_env in
  exists py_body_env, environment_relation body_env py_body_env /\
    forall r,
      pyevaluate py_body_env (translate_aux (nesting_depth body_env) body) r ->
      pyevaluate py_env (translate_aux (nesting_depth ml_env) (MLcase scrut brs)) r.
Proof.
  intros Henv Hvalues Hbranch Hscrut.
  destruct (translate_case_select (nesting_depth ml_env) py_env scrut brs
    g vs pvs benv body Hbranch Hscrut) as [Hbindings Hselect].
  destruct (bind_fields_context ml_env py_env g vs pvs benv body
    Henv Hvalues Hbindings) as [py_body_env [Hbodyenv Hfields]].
  exists py_body_env; split; [exact Hbodyenv |].
  intros r Hbody; apply Hselect; apply Hfields; exact Hbody.
Qed.

(** 再帰群の i 番目の関数は、正しい名前・引数・翻訳済み本体を持つ。
    環境や本体の評価とは独立した、定義列の翻訳と検索の対応。 *)
Lemma translate_fix_lookup depth defs fs i body :
  translate_aux depth (MLfix i defs) = PyLetRec fs i ->
  nth_error defs i = Some (MLlam body) ->
  nth_error fs i = Some
    (PyDef (PyLocal (depth + i)) (PyLocal (depth + length defs))
      (translate_aux (S (depth + length defs)) body)).
Proof.
  intros Htranslate Hlookup.
  cbn [translate_aux] in Htranslate; injection Htranslate as <-.
  set (n := length defs).
  match goal with
  | |- nth_error (?go 0 defs) i = _ =>
    assert (Hindex : forall es j k b, nth_error es k = Some (MLlam b) ->
      nth_error (go j es) k = Some
        (PyDef (PyLocal (depth + (j + k))) (PyLocal (depth + n))
          (translate_aux (S (depth + n)) b)))
  end.
  { induction es as [|e es IH]; intros j k b Hk.
    - destruct k; discriminate.
    - destruct k as [|k].
      + cbn in Hk; inversion Hk; subst e.
        cbn; rewrite Nat.add_0_r; reflexivity.
      + cbn in Hk |- *.
        rewrite (IH (S j) k b Hk).
        replace (S j + k) with (j + S k) by lia; reflexivity. }
  specialize (Hindex defs 0 i body Hlookup).
  exact Hindex.
Qed.

(** 対応する環境に再帰群を追加しても、環境の対応が保たれる。
    引数の追加は既存の environment_relation_push に任せる。 *)
Lemma recursive_environments_related ml_env py_env defs fs i :
  environment_relation ml_env py_env ->
  translate_aux (nesting_depth ml_env) (MLfix i defs) = PyLetRec fs i ->
  environment_relation (push_all (fix_values ml_env defs) ml_env)
    (rec_env py_env fs ++ py_env).
Proof.
  intros Henv Htranslate.
  set (d := nesting_depth ml_env) in *.
  set (n := length defs) in *.
  assert (Hsame : forall j, translate_aux d (MLfix j defs) = PyLetRec fs j).
  { intros j; cbn [translate_aux] in Htranslate |- *; congruence. }
  cbn [translate_aux] in Htranslate; injection Htranslate as Hdefs.
  match type of Hdefs with
  | ?go 0 defs = fs =>
    assert (Hlength : forall es j, length (go j es) = length es)
      by (induction es; intros j; cbn; auto)
  end.
  assert (Hlenfs : length fs = n).
  { rewrite <- Hdefs; apply Hlength. }
  match type of Hdefs with
  | ?go 0 defs = fs =>
    assert (Hnames : forall es j,
      map (fun jf => match snd jf with PyDef f _ _ =>
        (f, PyVRec py_env fs (fst jf)) end)
        (combine (seq j (length es)) (go j es)) =
      map (fun k => (PyLocal (d + k), PyVRec py_env fs k)) (seq j (length es)))
  end.
  { induction es; intros j; cbn; [reflexivity | rewrite IHes; reflexivity]. }
  assert (Hform : rec_env py_env fs =
    map (fun k => (PyLocal (d + k), PyVRec py_env fs k)) (seq 0 n)).
  { unfold rec_env; rewrite Hlenfs.
    pose proof (Hnames defs 0) as H; rewrite Hdefs in H; exact H. }
  (* 新しい再帰名は対応するクロージャを返す。 *)
  assert (Hget : forall count start j, start <= j < start + count ->
    plookup (PyLocal (d + j))
      (map (fun k => (PyLocal (d + k), PyVRec py_env fs k)) (seq start count)
        ++ py_env) = Some (PyVRec py_env fs j)).
  { induction count as [|count IH]; intros start j Hrange; [lia |].
    cbn [seq map app plookup pident_eqb].
    destruct (Nat.eqb (d + j) (d + start)) eqn:Heq.
    - apply Nat.eqb_eq in Heq; assert (j = start) by lia; subst; reflexivity.
    - apply Nat.eqb_neq in Heq; apply IH; lia. }
  (* 追加した名前と異なる名前の検索結果は変わらない。 *)
  assert (Hskip : forall ks x,
    (forall j, In j ks -> x <> PyLocal (d + j)) ->
    plookup x (map (fun k => (PyLocal (d + k), PyVRec py_env fs k)) ks ++ py_env) =
    plookup x py_env).
  { induction ks as [|k ks IH]; intros x Havoid; [reflexivity |].
    cbn [map app plookup].
    assert (Hneq : pident_eqb x (PyLocal (d + k)) = false).
    { destruct x as [a|g|]; cbn [pident_eqb]; auto.
      apply Nat.eqb_neq; intros Heq.
      apply (Havoid k (or_introl eq_refl)); subst; reflexivity. }
    rewrite Hneq; apply IH; intros j Hj; apply Havoid; right; exact Hj. }
  (* 局所変数の全検索結果が対応すれば、locals_relation を構成できる。 *)
  assert (Hcomplete : forall xs pe,
    (forall k v, nth_error xs k = Some v ->
      exists pv, plookup (PyLocal (length xs - S k)) pe = Some pv /\ value_relation v pv) ->
    locals_relation xs pe).
  { induction xs as [|v xs IH]; intros pe Hlookup; [constructor |].
    destruct (Hlookup 0 v eq_refl) as [pv [Hp Hv]].
    cbn [length Nat.sub] in Hp; rewrite Nat.sub_0_r in Hp.
    econstructor; [exact Hp | exact Hv |].
    apply IH; intros k w Hw; exact (Hlookup (S k) w Hw). }
  assert (Hfixlen : length (fix_values ml_env defs) = n).
  { unfold fix_values; rewrite length_rev, length_map, length_seq; reflexivity. }
  inversion Henv as [env pe Hlocals Hglobals]; subst env pe.
  constructor.
  - unfold push_all, locals_of.
    apply Hcomplete; intros k v Hnth.
    destruct (lt_dec k n) as [Hnew | Hold].
    + rewrite nth_error_app1 in Hnth by (rewrite Hfixlen; exact Hnew).
      unfold fix_values in Hnth.
      rewrite nth_error_rev, length_map, length_seq in Hnth.
      assert (Hkn : (k <? n) = true) by (apply Nat.ltb_lt; exact Hnew).
      change ((k <? length defs) = true) in Hkn.
      rewrite Hkn, nth_error_map, nth_error_seq in Hnth.
      assert (Hj : length defs - S k < length defs) by (unfold n in Hnew; lia).
      rewrite (proj2 (Nat.ltb_lt _ _) Hj) in Hnth; cbn in Hnth.
      inversion Hnth; subst v.
      exists (PyVRec py_env fs (length defs - S k)); split.
      * rewrite length_app, Hfixlen.
        replace (n + length (match ml_env with Environment l _ => l end) - S k)
          with (d + (length defs - S k))
          by (unfold d, nesting_depth, locals_of, n; lia).
        rewrite Hform; apply Hget; unfold n; lia.
      * apply VR_fix; [exact Henv | apply Hsame].
    + rewrite nth_error_app2 in Hnth by (rewrite Hfixlen; lia).
      rewrite Hfixlen in Hnth.
      destruct (locals_relation_lookup _ py_env (S (k - n)) v Hlocals
        (Nat.lt_0_succ _) Hnth) as [pv [Hp Hv]].
      exists pv; split; [| exact Hv].
      rewrite length_app, Hfixlen.
      replace (n + length (match ml_env with Environment l _ => l end) - S k)
        with (length (locals_of ml_env) - S (k - n))
        by (unfold locals_of; lia).
      rewrite Hform, Hskip; [exact Hp |].
      intros j Hj Heq; inversion Heq.
      assert (Hbound : k - n < length (locals_of ml_env)).
      { apply nth_error_Some; unfold locals_of; rewrite Hnth; discriminate. }
      unfold d, nesting_depth in *; lia.
  - cbn [push_all globals_of].
    inversion Hglobals as [G pe Hlookup]; subst.
    constructor; intros g v Hg.
    destruct (Hlookup g v Hg) as [pv [Hp Hv]].
    exists pv; split; [| exact Hv].
    rewrite Hform, Hskip; [exact Hp |].
    intros j Hj Heq; discriminate.
Qed.

(** 局所再帰関数の呼び出しが、対応する本体の評価環境を作る。
    関数値と引数が対応するなら、MiniML で引数と再帰群を追加した環境に
    対応する Python 環境が存在する。そこで本体を評価した結果は、Python の
    関数呼び出しの結果になる。本体自身の意味保存は帰納仮説に任せ、
    この補題は呼び出しの準備と結果の受け渡しを扱う。トップレベル再帰は対象外。 *)
Lemma recursive_call_context ml_env defs i body v pf pv :
  value_relation (VFix ml_env defs i) pf -> value_relation v pv ->
  nth_error defs i = Some (MLlam body) ->
  let body_env := push v (push_all (fix_values ml_env defs) ml_env) in
  exists py_body_env, environment_relation body_env py_body_env /\
    forall r,
      pyevaluate py_body_env (translate_aux (nesting_depth body_env) body) r ->
      pycall pf pv r.
Proof.
  intros Hfunction Harg Hlookup.
  inversion Hfunction as [| | | | env defs' j py_env fs Henv Htranslate]; subst.
  pose proof (translate_fix_lookup (nesting_depth ml_env) defs fs i body
    Htranslate Hlookup) as Hdef.
  pose proof (recursive_environments_related ml_env py_env defs fs i
    Henv Htranslate) as Hrecenv.
  pose proof (environment_relation_push _ _ v pv Hrecenv Harg) as Hbodyenv.
  exists ((PyLocal (nesting_depth (push_all (fix_values ml_env defs) ml_env)), pv)
    :: rec_env py_env fs ++ py_env).
  split; [exact Hbodyenv |].
  assert (Hdepth : nesting_depth (push_all (fix_values ml_env defs) ml_env) =
    nesting_depth ml_env + length defs).
  { unfold nesting_depth, push_all, locals_of, fix_values.
    rewrite length_app, length_rev, length_map, length_seq; lia. }
  intros r Hbody.
  change (pyevaluate
    ((PyLocal (nesting_depth (push_all (fix_values ml_env defs) ml_env)), pv)
      :: rec_env py_env fs ++ py_env)
    (translate_aux (S (nesting_depth (push_all (fix_values ml_env defs) ml_env))) body) r)
    in Hbody.
  rewrite Hdepth in Hbody.
  eapply pycall_rec; [exact Hdef | exact Hbody].
Qed.

Scheme evaluate_mut := Induction for evaluate Sort Prop
with evaluate_list_mut := Induction for evaluate_list Sort Prop
with evaluate_application_mut := Induction for evaluate_application Sort Prop
with apply_closure_mut := Induction for apply_closure Sort Prop.

(** 式の正常終了の保存。評価の四つの関係を相互帰納法で扱う。
    分岐選択・フィールド束縛・再帰定義検索・再帰環境対応の補題を用いる。 *)
Lemma translate_aux_correct py_env ml_env ml_expr v :
  evaluate ml_env ml_expr (Ok v) ->
  environment_relation ml_env py_env ->
  exists pv,
    pyevaluate py_env (translate_aux (nesting_depth ml_env) ml_expr) (Ok pv) /\
    value_relation v pv.
Proof.
  intros Hevaluate.
  remember (Ok v) as r eqn:Heq in Hevaluate.
  revert v Heq py_env.
  apply evaluate_mut with (e := ml_env) (m := ml_expr) (r := r) (e0 := Hevaluate)
    (P := fun env e r _ =>
      forall v, r = Ok v -> forall py_env,
      environment_relation env py_env ->
      exists pv,
        pyevaluate py_env (translate_aux (nesting_depth env) e) (Ok pv) /\
        value_relation v pv)
    (P0 := fun env es r _ =>
      forall vs, r = Ok vs -> forall py_env,
      environment_relation env py_env ->
      exists pvs,
        pyevaluate_list py_env (map (translate_aux (nesting_depth env)) es) (Ok pvs) /\
        values_relation vs pvs)
    (P1 := fun env vf args r _ =>
      forall v, r = Ok v -> forall py_env pvf pf,
      environment_relation env py_env -> value_relation vf pvf ->
      pyevaluate py_env pf (Ok pvf) ->
      exists pv,
        pyevaluate py_env
          (fold_left PyCall (map (translate_aux (nesting_depth env)) args) pf) (Ok pv) /\
        value_relation v pv)
    (P2 := fun vf va r _ =>
      forall v, r = Ok v -> forall pf pa,
      value_relation vf pf -> value_relation va pa ->
      exists pv, pycall pf pa (Ok pv) /\ value_relation v pv);
    clear ml_env ml_expr r Hevaluate.
  - (* 局所変数 *)
    intros env n v Hpos Hnth v' Heq py_env Henv; inversion Heq; subst v'.
    destruct Henv as [env py_env Hlocals Hglobals].
    destruct (locals_relation_lookup _ _ n v Hlocals Hpos Hnth)
      as [pv [Hlookup Hvalue]].
    exists pv; split; [apply pyeval_name; exact Hlookup | exact Hvalue].
  - (* lambda *)
    intros env b v Heq py_env Henv; inversion Heq; subst.
    eexists; split; [apply pyeval_lambda | apply VR_clos; exact Henv].
  - (* 関数適用 *)
    intros env f args vf r Hf IHf Happ IHapp v Heq py_env Henv.
    destruct (IHf vf eq_refl py_env Henv) as [pf [Hpf Hrel]].
    change (exists pv, pyevaluate py_env
      (fold_left PyCall (map (translate_aux (nesting_depth env)) args)
        (translate_aux (nesting_depth env) f)) (Ok pv) /\ value_relation v pv).
    eapply IHapp; eauto.
  - intros env f args m Hf IHf v Heq; discriminate.
  - (* let *)
    intros env e1 e2 v r H1 IH1 H2 IH2 w Heq py_env Henv.
    destruct (IH1 v eq_refl py_env Henv) as [pv [Hpv Hrel]].
    destruct (IH2 w Heq _ (environment_relation_push env py_env v pv Henv Hrel))
      as [pw [Hpw Hw]].
    exists pw; split; [| exact Hw].
    cbn [translate_aux]; eapply pyeval_call.
    + apply pyeval_lambda.
    + exact Hpv.
    + apply pycall_clos; exact Hpw.
  - intros env e1 e2 m H1 IH1 v Heq; discriminate.
  - (* グローバル変数 *)
    intros env g v Hlookup w Heq py_env Henv; inversion Heq; subst.
    destruct Henv as [env py_env Hlocals Hglobals].
    inversion Hglobals as [G pe Hrelated]; subst.
    destruct (Hrelated g w Hlookup) as [pv [Hp Hrel]].
    exists pv; split; [apply pyeval_name; exact Hp | exact Hrel].
  - (* コンストラクタ *)
    intros env g args r Hargs IHargs v Heq py_env Henv.
    destruct r as [vs|m]; cbn [map_result] in Heq; inversion Heq; subst.
    destruct (IHargs vs eq_refl py_env Henv) as [pvs [Hpvs Hrel]].
    exists (PyVTuple (PyVStr g :: pvs)); split; [| constructor; exact Hrel].
    change (pyevaluate py_env
      (PyTuple (PyStr g :: map (translate_aux (nesting_depth env)) args))
      (Ok (PyVTuple (PyVStr g :: pvs)))).
    apply pyeval_tuple with (r := Ok (PyVStr g :: pvs)).
    apply pyeval_list_cons; [apply pyeval_str | exact Hpvs].
  - (* match *)
    intros env s brs g vs benv b r Hs IHs Hbranch Hb IHb v Heq py_env Henv.
    destruct (IHs (VCons g vs) eq_refl py_env Henv) as [ps [Hps Hrel]].
    inversion Hrel as [tag fields pfields Hfields | | | |]; subst.
    destruct (translate_case_context env py_env s brs g vs pfields benv b
      Henv Hfields Hbranch Hps) as [body_env [Hbodyenv Hcontext]].
    destruct (IHb v eq_refl body_env Hbodyenv) as [pv [Hpv Hvalue]].
    exists pv; split; [apply Hcontext; exact Hpv | exact Hvalue].
  - intros env s brs m Hs IHs v Heq; discriminate.
  - (* 局所再帰群の生成 *)
    intros env i defs Hi v Heq py_env Henv; inversion Heq; subst.
    cbn [translate_aux].
    eexists; split.
    + apply pyeval_letrec.
      match goal with
      | |- i < length (?go 0 defs) =>
          assert (Hlen : forall es j, length (go j es) = length es)
            by (induction es; intros j; cbn; auto);
          rewrite Hlen; exact Hi
      end.
    + apply VR_fix; [exact Henv | reflexivity].
  - intros env m v Heq; discriminate.
  - (* dummy *)
    intros env v Heq py_env Henv; inversion Heq; subst.
    eexists; split; [apply pyeval_none | apply VR_dummy].
  - (* magic *)
    intros env e r He IHe v Heq py_env Henv; apply (IHe v Heq py_env Henv).
  - (* 整数 *)
    intros env n v Heq py_env Henv; inversion Heq; subst.
    eexists; split; [apply pyeval_int | apply VR_uint].
  - (* 空の式列 *)
    intros env vs Heq py_env Henv; inversion Heq; subst.
    exists []; split; constructor.
  - (* 式列の先頭と残り *)
    intros env e es v vs He IHe Hes IHes ws Heq py_env Henv; inversion Heq; subst.
    destruct (IHe v eq_refl py_env Henv) as [pv [Hpv Hv]].
    destruct (IHes vs eq_refl py_env Henv) as [pvs [Hpvs Hvs]].
    exists (pv :: pvs); split; cbn; constructor; assumption.
  - intros env e es m He IHe vs Heq; discriminate.
  - intros env e es v m He IHe Hes IHes vs Heq; discriminate.
  - (* 引数なし *)
    intros env vf v Heq py_env pvf pf Henv Hrel Hpf; inversion Heq; subst.
    exists pvf; split; assumption.
  - (* 引数を一つ適用してから、残りを適用 *)
    intros env vf a rest va vf' r Ha IHa Hcall IHcall Hrest IHrest
      v Heq py_env pvf pf Henv Hrel Hpf.
    destruct (IHa va eq_refl py_env Henv) as [pa [Hpa Hra]].
    destruct (IHcall vf' eq_refl pvf pa Hrel Hra) as [pf' [Hpf' Hrf']].
    cbn [map fold_left].
    eapply IHrest; eauto using pyeval_call.
  - intros env vf a rest m Ha IHa v Heq; discriminate.
  - intros env vf a rest va m Ha IHa Hcall IHcall v Heq; discriminate.
  - (* 通常のクロージャ呼び出し *)
    intros env b v r Hb IHb w Heq pf pa Hf Ha.
    inversion Hf; subst.
    match goal with Henv : environment_relation env ?pe |- _ =>
      destruct (IHb w eq_refl _ (environment_relation_push env pe v pa Henv Ha))
        as [pw [Hpw Hw]]
    end.
    exists pw; split; [apply pycall_clos; exact Hpw | exact Hw].
  - (* 局所再帰クロージャ呼び出し *)
    intros env defs i b v r Hnth Hb IHb w Heq pf pa Hf Ha.
    destruct (recursive_call_context env defs i b v pf pa Hf Ha Hnth)
      as [body_env [Hbodyenv Hcontext]].
    destruct (IHb w Heq body_env Hbodyenv) as [pw [Hpw Hw]].
    exists pw; split; [apply Hcontext; exact Hpw | exact Hw].
  - (* 現在の value_relation は VGFix を含まない。 *)
    intros env gs bodies j b v r Hnth Hb IHb w Heq pf pa Hf Ha.
    inversion Hf.
Qed.

(** MiniML の式 [ml_expr] が、グローバル環境 [ml_globals] だけの環境 ([init_env ml_globals])
    のもとで値 [v] に評価される ([Ok v]) なら、[ml_expr] を翻訳した Python の式を、
    対応する Python の環境 [py_env] で評価すると、[v] に対応する値になる。
    局所変数がないので、環境の対応は、グローバル環境の対応 ([globals_relation]) だけでよい。

    前提を [Ok] の場合に限るのは、Rocq の型検査を通った項から作った MiniML は、
    停止し、例外にも行き詰まりにもならないため (Rocq 処理系が正しいという仮定の一部)。
    [evaluate] 自体の定義は変えない。 *)
Theorem translate_correct py_env ml_globals ml_expr v :
  evaluate (init_env ml_globals) ml_expr (Ok v) ->
  globals_relation ml_globals py_env ->
  exists pv, pyevaluate py_env (translate ml_expr) (Ok pv) /\ value_relation v pv.
Proof.
  intros Hevaluate Hglobals.
  exact (translate_aux_correct py_env (init_env ml_globals) ml_expr v Hevaluate
           (ER (init_env ml_globals) py_env (LR_nil py_env) Hglobals)).
Qed.

(** * 外から観測できる結果の保存

    value_relation は関数の表現に translate_aux を使うが、それだけで
    関数の振る舞いを正しいと仮定するわけではない。まず、対応する関数と引数の
    正常終了する呼び出しが、対応する結果を返すことを独立した補題として示す。 *)
Lemma related_function_call_correct vf pf va pa v :
  value_relation vf pf -> value_relation va pa ->
  apply_closure vf va (Ok v) ->
  exists pv, pycall pf pa (Ok pv) /\ value_relation v pv.
Proof.
  intros Hfunction Harg Hcall.
  inversion Hcall as [env b a r Hb | env defs i b a r Hnth Hb |
    env gs bodies j b a r Hnth Hb]; subst.
  - inversion Hfunction; subst.
    match goal with
    | Henv : environment_relation ?env ?pe,
      Hbody : evaluate (push ?a ?env) ?body (Ok ?w) |- _ =>
      destruct (translate_aux_correct _ _ _ _ Hbody
        (environment_relation_push env pe a pa Henv Harg)) as [pv [Hpv Hvalue]]
    end.
    exists pv; split; [apply pycall_clos; exact Hpv | exact Hvalue].
  - destruct (recursive_call_context env defs i b va pf pa Hfunction Harg Hnth)
      as [body_env [Henv Hcontext]].
    destruct (translate_aux_correct _ _ _ _ Hb Henv) as [pv [Hpv Hvalue]].
    exists pv; split; [apply Hcontext; exact Hpv | exact Hvalue].
  - inversion Hfunction.
Qed.

(** 観測対象は、関数を含まない有限のデータ木。
    この型と両言語での表現は translate や value_relation に依存しない。
    通常の nat や list も、コンストラクタからなるデータ木として表せる。 *)
Inductive observable_data : Type :=
| DataInt (n : Z)
| DataDummy
| DataConstructor (tag : global) (fields : list observable_data).

Fixpoint ml_data_value (d : observable_data) : ml_val :=
  match d with
  | DataInt n => VUint n
  | DataDummy => VDummy
  | DataConstructor tag fields =>
      VCons tag
        ((fix go (ds : list observable_data) : list ml_val :=
          match ds with [] => [] | d :: ds => ml_data_value d :: go ds end) fields)
  end.

Fixpoint py_data_value (d : observable_data) : pval :=
  match d with
  | DataInt n => PyVInt n
  | DataDummy => PyVNone
  | DataConstructor tag fields =>
      PyVTuple (PyVStr tag ::
        (fix go (ds : list observable_data) : list pval :=
          match ds with [] => [] | d :: ds => py_data_value d :: go ds end) fields)
  end.

(** データについて value_relation が述べるのは、指定した表現との一致だけである。
    関数の対応や翻訳器の定義を使って、別のデータを対応させる余地はない。 *)
Lemma data_value_relation d pv :
  value_relation (ml_data_value d) pv <-> pv = py_data_value d.
Proof.
  revert d pv; fix IH 1; intros d pv.
  destruct d as [n| |tag fields].
  - split; [intros H; inversion H; reflexivity | intros ->; constructor].
  - split; [intros H; inversion H; reflexivity | intros ->; constructor].
  - assert (Hfields : forall pvs,
      values_relation (map ml_data_value fields) pvs <-> pvs = map py_data_value fields).
    { induction fields as [|d fields IHfields]; intros pvs.
      - split; [intros H; inversion H; reflexivity | intros ->; constructor].
      - split.
        + intros H; inversion H as [|v pv' vs pvs' Hv Hvs]; subst.
          apply IH in Hv; apply IHfields in Hvs; subst; reflexivity.
        + intros ->; constructor.
          * apply IH; reflexivity.
          * apply IHfields; reflexivity. }
    split.
    + intros H; inversion H as [g vs pvs Hvalues | | | |]; subst.
      change (values_relation (map ml_data_value fields) pvs) in Hvalues.
      apply Hfields in Hvalues; subst; reflexivity.
    + intros ->; constructor.
      change (values_relation (map ml_data_value fields) (map py_data_value fields)).
      apply Hfields; reflexivity.
Qed.

(** 閉じた ML 式が有限データ d を返すなら、翻訳後も同じ d の Python 表現を返す。
    主張に value_relation は現れず、期待する出力は翻訳器と独立に定義されている。
    関数や局所再帰を途中で使うことは制限しない。対象は PythonSem 上の評価である。 *)
Corollary translate_preserves_data e d :
  evaluate (init_env []) e (Ok (ml_data_value d)) ->
  pyevaluate prelude_env (translate e) (Ok (py_data_value d)).
Proof.
  intros Hevaluate.
  assert (Hglobals : globals_relation [] prelude_env).
  { constructor; intros g v H; discriminate. }
  destruct (translate_correct _ _ _ _ Hevaluate Hglobals) as [pv [Hpv Hvalue]].
  apply data_value_relation in Hvalue; subst; exact Hpv.
Qed.

(** 特に、変換前が整数 n を返すなら、変換後も同じ整数 n を返す。 *)
Corollary translate_preserves_integer e n :
  evaluate (init_env []) e (Ok (VUint n)) ->
  pyevaluate prelude_env (translate e) (Ok (PyVInt n)).
Proof.
  exact (translate_preserves_data e (DataInt n)).
Qed.

(** 閉じた ML 式が返した値 vf と、翻訳後が返した一つの値 pf について、
    任意の有限データを引数にして vf の呼び出しが有限データを返す場合、
    翻訳後の呼び出しも同じ内容を返す。正常終了の一方向の保存であり、
    発散・例外を含む観測同値や、任意の外部 Python 関数との同値は主張しない。 *)
Corollary translate_preserves_function_results e vf :
  evaluate (init_env []) e (Ok vf) ->
  exists pf, pyevaluate prelude_env (translate e) (Ok pf) /\
    forall input output,
      apply_closure vf (ml_data_value input) (Ok (ml_data_value output)) ->
      pycall pf (py_data_value input) (Ok (py_data_value output)).
Proof.
  intros Hevaluate.
  assert (Hglobals : globals_relation [] prelude_env).
  { constructor; intros g v H; discriminate. }
  destruct (translate_correct _ _ _ _ Hevaluate Hglobals) as [pf [Hpf Hfunction]].
  exists pf; split; [exact Hpf |].
  intros input output Hcall.
  assert (Harg : value_relation (ml_data_value input) (py_data_value input)).
  { apply data_value_relation; reflexivity. }
  destruct (related_function_call_correct _ _ _ _ _ Hfunction Harg Hcall)
    as [pv [Hpv Hvalue]].
  apply data_value_relation in Hvalue; subst; exact Hpv.
Qed.

(** * プログラムの翻訳の正しさ *)

(** 未定義 (TODO): 次を含む整形条件。
    - グローバルの参照は、より前の宣言か同じ fix 群のものに限る
      (Python 側の簡易モデルは作られた時点の環境を捕捉するため、前方参照を扱えない)
    - [Pusual] の分岐の [ml_ident] の個数が、コンストラクタの引数個数と一致する
    - [Pwild] の分岐の [ml_ident] の列が空
    - [MLfix] の各 def が [MLlam] *)
Parameter well_formed_program : list ml_decl -> Prop.

(** ** 初期のグローバル環境 ([Extraction Constant] で指定した項)

    [Extraction Constant] の項は、Python のソースの文字列として、出力の冒頭に
    [g_<名前> = <式>] で出力される。翻訳器は、その式も、Rocq の公理の本体も見ない
    ([pyexpr] で表現しない。検証の対象外)。そこで、定理は、初期のグローバル環境を引数にとる:

    - [ml_globals0] (MiniML 側) と [py_env0] (Python 側) が、[globals_relation] で対応する
      ([Extraction Constant] した項の Python の値が、MiniML 側の値に対応するという、
      **信頼の基盤の仮定**。定理は、この仮定が成り立つ範囲でだけ成り立つ)
    - [py_env0] は、出力の冒頭の補助関数 [raise_] を束縛している ([prelude_env] の内容)

    これらは、下の Section [Externals] の [Parameter] / [Axiom] として宣言する。
    外部の項を何も使わないときは、[ml_globals0 = []] と [py_env0 = prelude_env] で、
    どちらの公理も成り立つ。

    制限 (未対応): 外部の項が、関数の値 (呼び出される Python の関数) のときの対応は、まだない。
    [value_relation] の関数の値は、翻訳された本体のクロージャだけで、外部の Python の関数を
    呼ぶ規則が、[pycall] にも MiniML の [apply_closure] にもない。いまは、外部の項が
    関数でない値 (データ) のときだけ、[globals_relation] を満たせる。 *)
Section Externals.

  (** 初期のグローバル環境 (MiniML 側と Python 側)。信頼の基盤の公理として宣言するので、
      定理の statement には現れない ([Print Assumptions] には現れる)。 *)
  Parameter ml_globals0 : genv.
  Parameter py_env0 : penv.

  (** 外部の項の対応 (信頼の基盤) *)
  Axiom externals_related : globals_relation ml_globals0 py_env0.

  (** 補助関数 [raise_] が束縛されている *)
  Axiom prelude_included : plookup PyRuntimeRaise py_env0 = Some PyVRaise.

  Theorem translate_program_correct :
    forall ml_program final_globals,
      well_formed_program ml_program ->
      run ml_globals0 ml_program (Ok final_globals) ->
      exists py_env,
        pyrun py_env0 (translate_program ml_program) (Ok py_env) /\
        globals_relation final_globals py_env.
  Proof.
  Admitted.

  Theorem translate_program_correct_error :
    forall ml_program msg,
      well_formed_program ml_program ->
      run ml_globals0 ml_program (Error msg) ->
      pyrun py_env0 (translate_program ml_program) (Error msg).
  Proof.
  Admitted.

End Externals.
