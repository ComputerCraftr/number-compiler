theory Double_Reverse_Seed196_Image
  imports Double_Reverse_Seed196_Windows.Double_Reverse_Seed196_Windows
begin

definition rail4_image where
  "rail4_image right grow edge U = map (\<lambda>i.
    if right \<and> \<not> grow then
      if i = 13 then {w. \<exists>u\<in>U ! 13. \<exists>b<2. w = aperture_row u (5*b) True}
      else rail4_join True (U ! i) (U ! Suc i)
    else if i = 0 then
      (if grow then (\<lambda>u. (2*edge + threshold5_digit (hd u)) #
        take 3 (aperture_row u 0 True)) else (\<lambda>u. aperture_row u edge False)) ` (U ! 0)
    else rail4_join right (U ! (i-1)) (U ! i)) [0..<14]"

lemma rail4_member:
  "xs \<in> seed196_cover U \<Longrightarrow> i < 14 \<Longrightarrow> rail4 xs i \<in> U ! i"
  unfolding seed196_cover_def by blast

lemma rail4_left_image:
  assumes mem: "xs \<in> seed196_cover U"
  shows "aperture_row xs edge False \<in> seed196_cover (rail4_image False False edge U)"
proof -
  have len: "length xs = 17" using mem by (simp add: seed196_cover_def)
  have bucket: "rail4 (aperture_row xs edge False) i \<in> rail4_image False False edge U ! i"
    if ix: "i < 14" for i
  proof (cases i)
    case 0
    have m: "rail4 xs 0 \<in> U ! 0" by (rule rail4_member[OF mem]) simp
    show ?thesis using imageI[OF m, of "\<lambda>u. aperture_row u edge False"]
      by (simp add: 0 aperture_take_left len rail4_image_def)
  next
    case (Suc j)
    have j: "j < 13" "j < 14" "Suc j < 14" using ix Suc by arith+
    note join = rail4_join_sound[OF len j(1) rail4_member[OF mem j(2)]
      rail4_member[OF mem j(3)], where right=False and inlet=edge]
    show ?thesis using join j by (simp add: Suc rail4_image_def)
  qed
  show ?thesis using bucket len by (simp add: seed196_cover_def aperture_row_def)
qed

lemma rail4_right_image:
  assumes mem: "xs \<in> seed196_cover U" and bit: "b < 2"
  shows "aperture_row xs (5*b) True \<in> seed196_cover (rail4_image True False 0 U)"
proof -
  have len: "length xs = 17" using mem by (simp add: seed196_cover_def)
  have bucket: "rail4 (aperture_row xs (5*b) True) i \<in> rail4_image True False 0 U ! i"
    if ix: "i < 14" for i
  proof (cases "i = 13")
    case True
    have m: "rail4 xs 13 \<in> U ! 13" by (rule rail4_member[OF mem]) simp
    have fit: "13 \<le> length xs" using len by simp
    have eq: "rail4 (aperture_row xs (5*b) True) 13 = aperture_row (rail4 xs 13) (5*b) True"
    proof -
      have short: "length (drop 13 xs) \<le> 4" using len by simp
      have out: "length (aperture_row (drop 13 xs) (5*b) True) \<le> 4"
        using short by (simp add: aperture_row_def)
      show ?thesis by (simp add: rail4_drop_row[OF fit] take_all[OF short] take_all[OF out])
    qed
    show ?thesis using m bit by (simp add: True rail4_image_def eq; blast)
  next
    case False
    have j: "i < 13" "Suc i < 14" using ix False by arith+
    note join = rail4_join_sound[OF len j(1) rail4_member[OF mem ix]
      rail4_member[OF mem j(2)], where right=True and inlet="5*b"]
    show ?thesis using join ix False by (simp add: rail4_image_def)
  qed
  show ?thesis using bucket len by (simp add: seed196_cover_def aperture_row_def)
qed

definition rail4_grow where
  "rail4_grow d xs = (2*d + threshold5_digit (hd xs)) # take 16 (aperture_row xs 0 True)"

lemma rail4_growth_image:
  assumes mem: "xs \<in> seed196_cover U"
  shows "rail4_grow d xs \<in> seed196_cover (rail4_image True True d U)"
proof -
  have len: "length xs = 17" using mem by (simp add: seed196_cover_def)
  have bucket: "rail4 (rail4_grow d xs) i \<in> rail4_image True True d U ! i"
    if ix: "i < 14" for i
  proof (cases i)
    case 0
    have m: "rail4 xs 0 \<in> U ! 0" by (rule rail4_member[OF mem]) simp
    have eq: "take 3 (aperture_row (take 4 xs) 0 True) = take 3 (aperture_row xs 0 True)"
      using aperture_take_growth[of 4 xs] len by simp
    have four: "take 4 (x # ys) = x # take 3 ys" for x :: nat and ys
      by (simp add: numeral_eq_Suc)
    show ?thesis using imageI[OF m, of "\<lambda>u. (2*d + threshold5_digit (hd u)) #
        take 3 (aperture_row u 0 True)"]
      by (simp add: 0 rail4_grow_def rail4_image_def four eq)
  next
    case (Suc j)
    have j: "j < 13" "j < 14" "Suc j < 14" "4 \<le> 16-j" using ix Suc by arith+
    note join = rail4_join_sound[OF len j(1) rail4_member[OF mem j(2)]
      rail4_member[OF mem j(3)], where right=True and inlet=0]
    show ?thesis using join j by (simp add: Suc rail4_grow_def rail4_image_def drop_take min.absorb1)
  qed
  show ?thesis using bucket len by (simp add: seed196_cover_def rail4_grow_def aperture_row_def)
qed

definition rail4_block where
  "rail4_block port U =
    (let (a,b,c,d) = port;
         H = rail4_image False False (5*a) U;
         Y = rail4_image True False 0 H;
         V = rail4_image False False (5*c) Y
     in rail4_image True True d V)"

lemma rail4_block_sound:
  assumes mem: "xs \<in> seed196_cover U" and bit: "e < 2"
  shows "fst (aperture_four xs port e) \<in> seed196_cover (rail4_block port U)"
proof -
  obtain a b c d where port: "port = (a,b,c,d)" by (cases port) auto
  have len: "length xs = 17" using mem by (simp add: seed196_cover_def)
  note h = rail4_left_image[OF mem, where edge="5*a"]
  note y = rail4_right_image[OF h bit]
  note v = rail4_left_image[OF y, where edge="5*c"]
  show ?thesis using rail4_growth_image[OF v, of d]
    by (simp add: aperture_four_def rail4_block_def port Let_def len rail4_grow_def)
qed

lemma rail4_block_segment:
  assumes head: "\<And>w. w \<in> U ! 0 \<Longrightarrow> aperture_emission_signature w = label"
  shows "seed196_segment k [label] (seed196_cover U)
     (seed196_cover (rail4_block (seed196_physical_port k) U))"
proof -
  let ?out = "seed196_cover (rail4_block (seed196_physical_port k) U)"
  let ?states = "\<lambda>i::nat. if i=0 then seed196_cover U else ?out"
  show ?thesis unfolding seed196_segment_def
    by (rule exI[where x="?states"]; simp; intro ballI conjI)
      (auto intro: seed196_cover_signature[OF _ head] rail4_block_sound)
qed

ML \<open>
 val checked = @{thms rail4_left_image rail4_right_image rail4_growth_image
   rail4_block_sound rail4_block_segment};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted block image";
\<close>
end
