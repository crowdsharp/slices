import Subcubic.Wheel210FinitePart11

/-! Generated exact downward-rounded block sums. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace Subcubic.Wheel210.Finite

theorem block_table_12 :
    wheelScaledBlock 100000000 1216 64 = 1326792 ∧
    wheelScaledBlock 100000000 1280 28 = 540617 ∧
    wheelScaledBlock 100000000 1308 36 = 551568 ∧
    wheelScaledBlock 100000000 1344 64 = 909885 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h1217 : wheelScaledTerm 100000000 1217 = 82236 := by
      rw [wheelScaledTerm_of_factors _ _ [1217] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1218 : wheelScaledTerm 100000000 1218 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1219 : wheelScaledTerm 100000000 1219 = 87412 := by
      rw [wheelScaledTerm_of_factors _ _ [23,53] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1220 : wheelScaledTerm 100000000 1220 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1221 : wheelScaledTerm 100000000 1221 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1222 : wheelScaledTerm 100000000 1222 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1223 : wheelScaledTerm 100000000 1223 = 81833 := by
      rw [wheelScaledTerm_of_factors _ _ [1223] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1224 : wheelScaledTerm 100000000 1224 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1225 : wheelScaledTerm 100000000 1225 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1226 : wheelScaledTerm 100000000 1226 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1227 : wheelScaledTerm 100000000 1227 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1228 : wheelScaledTerm 100000000 1228 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1229 : wheelScaledTerm 100000000 1229 = 81433 := by
      rw [wheelScaledTerm_of_factors _ _ [1229] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1230 : wheelScaledTerm 100000000 1230 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1231 : wheelScaledTerm 100000000 1231 = 81300 := by
      rw [wheelScaledTerm_of_factors _ _ [1231] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1232 : wheelScaledTerm 100000000 1232 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1233 : wheelScaledTerm 100000000 1233 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1234 : wheelScaledTerm 100000000 1234 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1235 : wheelScaledTerm 100000000 1235 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1236 : wheelScaledTerm 100000000 1236 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1237 : wheelScaledTerm 100000000 1237 = 80906 := by
      rw [wheelScaledTerm_of_factors _ _ [1237] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1238 : wheelScaledTerm 100000000 1238 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1239 : wheelScaledTerm 100000000 1239 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1240 : wheelScaledTerm 100000000 1240 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1241 : wheelScaledTerm 100000000 1241 = 86805 := by
      rw [wheelScaledTerm_of_factors _ _ [17,73] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1242 : wheelScaledTerm 100000000 1242 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1243 : wheelScaledTerm 100000000 1243 = 89285 := by
      rw [wheelScaledTerm_of_factors _ _ [11,113] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1244 : wheelScaledTerm 100000000 1244 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1245 : wheelScaledTerm 100000000 1245 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1246 : wheelScaledTerm 100000000 1246 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1247 : wheelScaledTerm 100000000 1247 = 85034 := by
      rw [wheelScaledTerm_of_factors _ _ [29,43] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1248 : wheelScaledTerm 100000000 1248 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1249 : wheelScaledTerm 100000000 1249 = 80128 := by
      rw [wheelScaledTerm_of_factors _ _ [1249] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1250 : wheelScaledTerm 100000000 1250 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1251 : wheelScaledTerm 100000000 1251 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1252 : wheelScaledTerm 100000000 1252 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1253 : wheelScaledTerm 100000000 1253 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1254 : wheelScaledTerm 100000000 1254 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1255 : wheelScaledTerm 100000000 1255 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1256 : wheelScaledTerm 100000000 1256 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1257 : wheelScaledTerm 100000000 1257 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1258 : wheelScaledTerm 100000000 1258 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1259 : wheelScaledTerm 100000000 1259 = 79491 := by
      rw [wheelScaledTerm_of_factors _ _ [1259] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1260 : wheelScaledTerm 100000000 1260 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1261 : wheelScaledTerm 100000000 1261 = 86805 := by
      rw [wheelScaledTerm_of_factors _ _ [13,97] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1262 : wheelScaledTerm 100000000 1262 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1263 : wheelScaledTerm 100000000 1263 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1264 : wheelScaledTerm 100000000 1264 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1265 : wheelScaledTerm 100000000 1265 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1266 : wheelScaledTerm 100000000 1266 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1267 : wheelScaledTerm 100000000 1267 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1268 : wheelScaledTerm 100000000 1268 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1269 : wheelScaledTerm 100000000 1269 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1270 : wheelScaledTerm 100000000 1270 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1271 : wheelScaledTerm 100000000 1271 = 83333 := by
      rw [wheelScaledTerm_of_factors _ _ [31,41] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1272 : wheelScaledTerm 100000000 1272 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1273 : wheelScaledTerm 100000000 1273 = 84175 := by
      rw [wheelScaledTerm_of_factors _ _ [19,67] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1274 : wheelScaledTerm 100000000 1274 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1275 : wheelScaledTerm 100000000 1275 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1276 : wheelScaledTerm 100000000 1276 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1277 : wheelScaledTerm 100000000 1277 = 78369 := by
      rw [wheelScaledTerm_of_factors _ _ [1277] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1278 : wheelScaledTerm 100000000 1278 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1279 : wheelScaledTerm 100000000 1279 = 78247 := by
      rw [wheelScaledTerm_of_factors _ _ [1279] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1280 : wheelScaledTerm 100000000 1280 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1216 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1216 1 = 82236 := wheelScaledBlock_step b0 h1217
    have b2 : wheelScaledBlock 100000000 1216 2 = 82236 := wheelScaledBlock_step b1 h1218
    have b3 : wheelScaledBlock 100000000 1216 3 = 169648 := wheelScaledBlock_step b2 h1219
    have b4 : wheelScaledBlock 100000000 1216 4 = 169648 := wheelScaledBlock_step b3 h1220
    have b5 : wheelScaledBlock 100000000 1216 5 = 169648 := wheelScaledBlock_step b4 h1221
    have b6 : wheelScaledBlock 100000000 1216 6 = 169648 := wheelScaledBlock_step b5 h1222
    have b7 : wheelScaledBlock 100000000 1216 7 = 251481 := wheelScaledBlock_step b6 h1223
    have b8 : wheelScaledBlock 100000000 1216 8 = 251481 := wheelScaledBlock_step b7 h1224
    have b9 : wheelScaledBlock 100000000 1216 9 = 251481 := wheelScaledBlock_step b8 h1225
    have b10 : wheelScaledBlock 100000000 1216 10 = 251481 := wheelScaledBlock_step b9 h1226
    have b11 : wheelScaledBlock 100000000 1216 11 = 251481 := wheelScaledBlock_step b10 h1227
    have b12 : wheelScaledBlock 100000000 1216 12 = 251481 := wheelScaledBlock_step b11 h1228
    have b13 : wheelScaledBlock 100000000 1216 13 = 332914 := wheelScaledBlock_step b12 h1229
    have b14 : wheelScaledBlock 100000000 1216 14 = 332914 := wheelScaledBlock_step b13 h1230
    have b15 : wheelScaledBlock 100000000 1216 15 = 414214 := wheelScaledBlock_step b14 h1231
    have b16 : wheelScaledBlock 100000000 1216 16 = 414214 := wheelScaledBlock_step b15 h1232
    have b17 : wheelScaledBlock 100000000 1216 17 = 414214 := wheelScaledBlock_step b16 h1233
    have b18 : wheelScaledBlock 100000000 1216 18 = 414214 := wheelScaledBlock_step b17 h1234
    have b19 : wheelScaledBlock 100000000 1216 19 = 414214 := wheelScaledBlock_step b18 h1235
    have b20 : wheelScaledBlock 100000000 1216 20 = 414214 := wheelScaledBlock_step b19 h1236
    have b21 : wheelScaledBlock 100000000 1216 21 = 495120 := wheelScaledBlock_step b20 h1237
    have b22 : wheelScaledBlock 100000000 1216 22 = 495120 := wheelScaledBlock_step b21 h1238
    have b23 : wheelScaledBlock 100000000 1216 23 = 495120 := wheelScaledBlock_step b22 h1239
    have b24 : wheelScaledBlock 100000000 1216 24 = 495120 := wheelScaledBlock_step b23 h1240
    have b25 : wheelScaledBlock 100000000 1216 25 = 581925 := wheelScaledBlock_step b24 h1241
    have b26 : wheelScaledBlock 100000000 1216 26 = 581925 := wheelScaledBlock_step b25 h1242
    have b27 : wheelScaledBlock 100000000 1216 27 = 671210 := wheelScaledBlock_step b26 h1243
    have b28 : wheelScaledBlock 100000000 1216 28 = 671210 := wheelScaledBlock_step b27 h1244
    have b29 : wheelScaledBlock 100000000 1216 29 = 671210 := wheelScaledBlock_step b28 h1245
    have b30 : wheelScaledBlock 100000000 1216 30 = 671210 := wheelScaledBlock_step b29 h1246
    have b31 : wheelScaledBlock 100000000 1216 31 = 756244 := wheelScaledBlock_step b30 h1247
    have b32 : wheelScaledBlock 100000000 1216 32 = 756244 := wheelScaledBlock_step b31 h1248
    have b33 : wheelScaledBlock 100000000 1216 33 = 836372 := wheelScaledBlock_step b32 h1249
    have b34 : wheelScaledBlock 100000000 1216 34 = 836372 := wheelScaledBlock_step b33 h1250
    have b35 : wheelScaledBlock 100000000 1216 35 = 836372 := wheelScaledBlock_step b34 h1251
    have b36 : wheelScaledBlock 100000000 1216 36 = 836372 := wheelScaledBlock_step b35 h1252
    have b37 : wheelScaledBlock 100000000 1216 37 = 836372 := wheelScaledBlock_step b36 h1253
    have b38 : wheelScaledBlock 100000000 1216 38 = 836372 := wheelScaledBlock_step b37 h1254
    have b39 : wheelScaledBlock 100000000 1216 39 = 836372 := wheelScaledBlock_step b38 h1255
    have b40 : wheelScaledBlock 100000000 1216 40 = 836372 := wheelScaledBlock_step b39 h1256
    have b41 : wheelScaledBlock 100000000 1216 41 = 836372 := wheelScaledBlock_step b40 h1257
    have b42 : wheelScaledBlock 100000000 1216 42 = 836372 := wheelScaledBlock_step b41 h1258
    have b43 : wheelScaledBlock 100000000 1216 43 = 915863 := wheelScaledBlock_step b42 h1259
    have b44 : wheelScaledBlock 100000000 1216 44 = 915863 := wheelScaledBlock_step b43 h1260
    have b45 : wheelScaledBlock 100000000 1216 45 = 1002668 := wheelScaledBlock_step b44 h1261
    have b46 : wheelScaledBlock 100000000 1216 46 = 1002668 := wheelScaledBlock_step b45 h1262
    have b47 : wheelScaledBlock 100000000 1216 47 = 1002668 := wheelScaledBlock_step b46 h1263
    have b48 : wheelScaledBlock 100000000 1216 48 = 1002668 := wheelScaledBlock_step b47 h1264
    have b49 : wheelScaledBlock 100000000 1216 49 = 1002668 := wheelScaledBlock_step b48 h1265
    have b50 : wheelScaledBlock 100000000 1216 50 = 1002668 := wheelScaledBlock_step b49 h1266
    have b51 : wheelScaledBlock 100000000 1216 51 = 1002668 := wheelScaledBlock_step b50 h1267
    have b52 : wheelScaledBlock 100000000 1216 52 = 1002668 := wheelScaledBlock_step b51 h1268
    have b53 : wheelScaledBlock 100000000 1216 53 = 1002668 := wheelScaledBlock_step b52 h1269
    have b54 : wheelScaledBlock 100000000 1216 54 = 1002668 := wheelScaledBlock_step b53 h1270
    have b55 : wheelScaledBlock 100000000 1216 55 = 1086001 := wheelScaledBlock_step b54 h1271
    have b56 : wheelScaledBlock 100000000 1216 56 = 1086001 := wheelScaledBlock_step b55 h1272
    have b57 : wheelScaledBlock 100000000 1216 57 = 1170176 := wheelScaledBlock_step b56 h1273
    have b58 : wheelScaledBlock 100000000 1216 58 = 1170176 := wheelScaledBlock_step b57 h1274
    have b59 : wheelScaledBlock 100000000 1216 59 = 1170176 := wheelScaledBlock_step b58 h1275
    have b60 : wheelScaledBlock 100000000 1216 60 = 1170176 := wheelScaledBlock_step b59 h1276
    have b61 : wheelScaledBlock 100000000 1216 61 = 1248545 := wheelScaledBlock_step b60 h1277
    have b62 : wheelScaledBlock 100000000 1216 62 = 1248545 := wheelScaledBlock_step b61 h1278
    have b63 : wheelScaledBlock 100000000 1216 63 = 1326792 := wheelScaledBlock_step b62 h1279
    have b64 : wheelScaledBlock 100000000 1216 64 = 1326792 := wheelScaledBlock_step b63 h1280
    exact b64
  ·
    have h1281 : wheelScaledTerm 100000000 1281 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1282 : wheelScaledTerm 100000000 1282 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1283 : wheelScaledTerm 100000000 1283 = 78003 := by
      rw [wheelScaledTerm_of_factors _ _ [1283] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1284 : wheelScaledTerm 100000000 1284 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1285 : wheelScaledTerm 100000000 1285 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1286 : wheelScaledTerm 100000000 1286 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1287 : wheelScaledTerm 100000000 1287 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1288 : wheelScaledTerm 100000000 1288 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1289 : wheelScaledTerm 100000000 1289 = 77639 := by
      rw [wheelScaledTerm_of_factors _ _ [1289] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1290 : wheelScaledTerm 100000000 1290 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1291 : wheelScaledTerm 100000000 1291 = 77519 := by
      rw [wheelScaledTerm_of_factors _ _ [1291] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1292 : wheelScaledTerm 100000000 1292 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1293 : wheelScaledTerm 100000000 1293 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1294 : wheelScaledTerm 100000000 1294 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1295 : wheelScaledTerm 100000000 1295 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1296 : wheelScaledTerm 100000000 1296 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1297 : wheelScaledTerm 100000000 1297 = 77160 := by
      rw [wheelScaledTerm_of_factors _ _ [1297] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1298 : wheelScaledTerm 100000000 1298 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1299 : wheelScaledTerm 100000000 1299 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1300 : wheelScaledTerm 100000000 1300 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1301 : wheelScaledTerm 100000000 1301 = 76923 := by
      rw [wheelScaledTerm_of_factors _ _ [1301] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1302 : wheelScaledTerm 100000000 1302 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1303 : wheelScaledTerm 100000000 1303 = 76804 := by
      rw [wheelScaledTerm_of_factors _ _ [1303] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1304 : wheelScaledTerm 100000000 1304 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1305 : wheelScaledTerm 100000000 1305 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1306 : wheelScaledTerm 100000000 1306 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1307 : wheelScaledTerm 100000000 1307 = 76569 := by
      rw [wheelScaledTerm_of_factors _ _ [1307] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1308 : wheelScaledTerm 100000000 1308 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1280 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1280 1 = 0 := wheelScaledBlock_step b0 h1281
    have b2 : wheelScaledBlock 100000000 1280 2 = 0 := wheelScaledBlock_step b1 h1282
    have b3 : wheelScaledBlock 100000000 1280 3 = 78003 := wheelScaledBlock_step b2 h1283
    have b4 : wheelScaledBlock 100000000 1280 4 = 78003 := wheelScaledBlock_step b3 h1284
    have b5 : wheelScaledBlock 100000000 1280 5 = 78003 := wheelScaledBlock_step b4 h1285
    have b6 : wheelScaledBlock 100000000 1280 6 = 78003 := wheelScaledBlock_step b5 h1286
    have b7 : wheelScaledBlock 100000000 1280 7 = 78003 := wheelScaledBlock_step b6 h1287
    have b8 : wheelScaledBlock 100000000 1280 8 = 78003 := wheelScaledBlock_step b7 h1288
    have b9 : wheelScaledBlock 100000000 1280 9 = 155642 := wheelScaledBlock_step b8 h1289
    have b10 : wheelScaledBlock 100000000 1280 10 = 155642 := wheelScaledBlock_step b9 h1290
    have b11 : wheelScaledBlock 100000000 1280 11 = 233161 := wheelScaledBlock_step b10 h1291
    have b12 : wheelScaledBlock 100000000 1280 12 = 233161 := wheelScaledBlock_step b11 h1292
    have b13 : wheelScaledBlock 100000000 1280 13 = 233161 := wheelScaledBlock_step b12 h1293
    have b14 : wheelScaledBlock 100000000 1280 14 = 233161 := wheelScaledBlock_step b13 h1294
    have b15 : wheelScaledBlock 100000000 1280 15 = 233161 := wheelScaledBlock_step b14 h1295
    have b16 : wheelScaledBlock 100000000 1280 16 = 233161 := wheelScaledBlock_step b15 h1296
    have b17 : wheelScaledBlock 100000000 1280 17 = 310321 := wheelScaledBlock_step b16 h1297
    have b18 : wheelScaledBlock 100000000 1280 18 = 310321 := wheelScaledBlock_step b17 h1298
    have b19 : wheelScaledBlock 100000000 1280 19 = 310321 := wheelScaledBlock_step b18 h1299
    have b20 : wheelScaledBlock 100000000 1280 20 = 310321 := wheelScaledBlock_step b19 h1300
    have b21 : wheelScaledBlock 100000000 1280 21 = 387244 := wheelScaledBlock_step b20 h1301
    have b22 : wheelScaledBlock 100000000 1280 22 = 387244 := wheelScaledBlock_step b21 h1302
    have b23 : wheelScaledBlock 100000000 1280 23 = 464048 := wheelScaledBlock_step b22 h1303
    have b24 : wheelScaledBlock 100000000 1280 24 = 464048 := wheelScaledBlock_step b23 h1304
    have b25 : wheelScaledBlock 100000000 1280 25 = 464048 := wheelScaledBlock_step b24 h1305
    have b26 : wheelScaledBlock 100000000 1280 26 = 464048 := wheelScaledBlock_step b25 h1306
    have b27 : wheelScaledBlock 100000000 1280 27 = 540617 := wheelScaledBlock_step b26 h1307
    have b28 : wheelScaledBlock 100000000 1280 28 = 540617 := wheelScaledBlock_step b27 h1308
    exact b28
  ·
    have h1309 : wheelScaledTerm 100000000 1309 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1310 : wheelScaledTerm 100000000 1310 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1311 : wheelScaledTerm 100000000 1311 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1312 : wheelScaledTerm 100000000 1312 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1313 : wheelScaledTerm 100000000 1313 = 83333 := by
      rw [wheelScaledTerm_of_factors _ _ [13,101] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1314 : wheelScaledTerm 100000000 1314 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1315 : wheelScaledTerm 100000000 1315 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1316 : wheelScaledTerm 100000000 1316 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1317 : wheelScaledTerm 100000000 1317 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1318 : wheelScaledTerm 100000000 1318 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1319 : wheelScaledTerm 100000000 1319 = 75872 := by
      rw [wheelScaledTerm_of_factors _ _ [1319] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1320 : wheelScaledTerm 100000000 1320 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1321 : wheelScaledTerm 100000000 1321 = 75757 := by
      rw [wheelScaledTerm_of_factors _ _ [1321] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1322 : wheelScaledTerm 100000000 1322 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1323 : wheelScaledTerm 100000000 1323 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1324 : wheelScaledTerm 100000000 1324 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1325 : wheelScaledTerm 100000000 1325 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1326 : wheelScaledTerm 100000000 1326 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1327 : wheelScaledTerm 100000000 1327 = 75414 := by
      rw [wheelScaledTerm_of_factors _ _ [1327] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1328 : wheelScaledTerm 100000000 1328 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1329 : wheelScaledTerm 100000000 1329 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1330 : wheelScaledTerm 100000000 1330 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1331 : wheelScaledTerm 100000000 1331 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [11,11,11] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1332 : wheelScaledTerm 100000000 1332 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1333 : wheelScaledTerm 100000000 1333 = 79365 := by
      rw [wheelScaledTerm_of_factors _ _ [31,43] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1334 : wheelScaledTerm 100000000 1334 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1335 : wheelScaledTerm 100000000 1335 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1336 : wheelScaledTerm 100000000 1336 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1337 : wheelScaledTerm 100000000 1337 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1338 : wheelScaledTerm 100000000 1338 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1339 : wheelScaledTerm 100000000 1339 = 81699 := by
      rw [wheelScaledTerm_of_factors _ _ [13,103] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1340 : wheelScaledTerm 100000000 1340 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1341 : wheelScaledTerm 100000000 1341 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1342 : wheelScaledTerm 100000000 1342 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1343 : wheelScaledTerm 100000000 1343 = 80128 := by
      rw [wheelScaledTerm_of_factors _ _ [17,79] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1344 : wheelScaledTerm 100000000 1344 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1308 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1308 1 = 0 := wheelScaledBlock_step b0 h1309
    have b2 : wheelScaledBlock 100000000 1308 2 = 0 := wheelScaledBlock_step b1 h1310
    have b3 : wheelScaledBlock 100000000 1308 3 = 0 := wheelScaledBlock_step b2 h1311
    have b4 : wheelScaledBlock 100000000 1308 4 = 0 := wheelScaledBlock_step b3 h1312
    have b5 : wheelScaledBlock 100000000 1308 5 = 83333 := wheelScaledBlock_step b4 h1313
    have b6 : wheelScaledBlock 100000000 1308 6 = 83333 := wheelScaledBlock_step b5 h1314
    have b7 : wheelScaledBlock 100000000 1308 7 = 83333 := wheelScaledBlock_step b6 h1315
    have b8 : wheelScaledBlock 100000000 1308 8 = 83333 := wheelScaledBlock_step b7 h1316
    have b9 : wheelScaledBlock 100000000 1308 9 = 83333 := wheelScaledBlock_step b8 h1317
    have b10 : wheelScaledBlock 100000000 1308 10 = 83333 := wheelScaledBlock_step b9 h1318
    have b11 : wheelScaledBlock 100000000 1308 11 = 159205 := wheelScaledBlock_step b10 h1319
    have b12 : wheelScaledBlock 100000000 1308 12 = 159205 := wheelScaledBlock_step b11 h1320
    have b13 : wheelScaledBlock 100000000 1308 13 = 234962 := wheelScaledBlock_step b12 h1321
    have b14 : wheelScaledBlock 100000000 1308 14 = 234962 := wheelScaledBlock_step b13 h1322
    have b15 : wheelScaledBlock 100000000 1308 15 = 234962 := wheelScaledBlock_step b14 h1323
    have b16 : wheelScaledBlock 100000000 1308 16 = 234962 := wheelScaledBlock_step b15 h1324
    have b17 : wheelScaledBlock 100000000 1308 17 = 234962 := wheelScaledBlock_step b16 h1325
    have b18 : wheelScaledBlock 100000000 1308 18 = 234962 := wheelScaledBlock_step b17 h1326
    have b19 : wheelScaledBlock 100000000 1308 19 = 310376 := wheelScaledBlock_step b18 h1327
    have b20 : wheelScaledBlock 100000000 1308 20 = 310376 := wheelScaledBlock_step b19 h1328
    have b21 : wheelScaledBlock 100000000 1308 21 = 310376 := wheelScaledBlock_step b20 h1329
    have b22 : wheelScaledBlock 100000000 1308 22 = 310376 := wheelScaledBlock_step b21 h1330
    have b23 : wheelScaledBlock 100000000 1308 23 = 310376 := wheelScaledBlock_step b22 h1331
    have b24 : wheelScaledBlock 100000000 1308 24 = 310376 := wheelScaledBlock_step b23 h1332
    have b25 : wheelScaledBlock 100000000 1308 25 = 389741 := wheelScaledBlock_step b24 h1333
    have b26 : wheelScaledBlock 100000000 1308 26 = 389741 := wheelScaledBlock_step b25 h1334
    have b27 : wheelScaledBlock 100000000 1308 27 = 389741 := wheelScaledBlock_step b26 h1335
    have b28 : wheelScaledBlock 100000000 1308 28 = 389741 := wheelScaledBlock_step b27 h1336
    have b29 : wheelScaledBlock 100000000 1308 29 = 389741 := wheelScaledBlock_step b28 h1337
    have b30 : wheelScaledBlock 100000000 1308 30 = 389741 := wheelScaledBlock_step b29 h1338
    have b31 : wheelScaledBlock 100000000 1308 31 = 471440 := wheelScaledBlock_step b30 h1339
    have b32 : wheelScaledBlock 100000000 1308 32 = 471440 := wheelScaledBlock_step b31 h1340
    have b33 : wheelScaledBlock 100000000 1308 33 = 471440 := wheelScaledBlock_step b32 h1341
    have b34 : wheelScaledBlock 100000000 1308 34 = 471440 := wheelScaledBlock_step b33 h1342
    have b35 : wheelScaledBlock 100000000 1308 35 = 551568 := wheelScaledBlock_step b34 h1343
    have b36 : wheelScaledBlock 100000000 1308 36 = 551568 := wheelScaledBlock_step b35 h1344
    exact b36
  ·
    have h1345 : wheelScaledTerm 100000000 1345 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1346 : wheelScaledTerm 100000000 1346 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1347 : wheelScaledTerm 100000000 1347 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1348 : wheelScaledTerm 100000000 1348 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1349 : wheelScaledTerm 100000000 1349 = 79365 := by
      rw [wheelScaledTerm_of_factors _ _ [19,71] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1350 : wheelScaledTerm 100000000 1350 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1351 : wheelScaledTerm 100000000 1351 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1352 : wheelScaledTerm 100000000 1352 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1353 : wheelScaledTerm 100000000 1353 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1354 : wheelScaledTerm 100000000 1354 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1355 : wheelScaledTerm 100000000 1355 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1356 : wheelScaledTerm 100000000 1356 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1357 : wheelScaledTerm 100000000 1357 = 78369 := by
      rw [wheelScaledTerm_of_factors _ _ [23,59] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1358 : wheelScaledTerm 100000000 1358 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1359 : wheelScaledTerm 100000000 1359 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1360 : wheelScaledTerm 100000000 1360 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1361 : wheelScaledTerm 100000000 1361 = 73529 := by
      rw [wheelScaledTerm_of_factors _ _ [1361] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1362 : wheelScaledTerm 100000000 1362 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1363 : wheelScaledTerm 100000000 1363 = 77639 := by
      rw [wheelScaledTerm_of_factors _ _ [29,47] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1364 : wheelScaledTerm 100000000 1364 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1365 : wheelScaledTerm 100000000 1365 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1366 : wheelScaledTerm 100000000 1366 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1367 : wheelScaledTerm 100000000 1367 = 73206 := by
      rw [wheelScaledTerm_of_factors _ _ [1367] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1368 : wheelScaledTerm 100000000 1368 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1369 : wheelScaledTerm 100000000 1369 = 0 := by
      rw [wheelScaledTerm_of_factors _ _ [37,37] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1370 : wheelScaledTerm 100000000 1370 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1371 : wheelScaledTerm 100000000 1371 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1372 : wheelScaledTerm 100000000 1372 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1373 : wheelScaledTerm 100000000 1373 = 72886 := by
      rw [wheelScaledTerm_of_factors _ _ [1373] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1374 : wheelScaledTerm 100000000 1374 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1375 : wheelScaledTerm 100000000 1375 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1376 : wheelScaledTerm 100000000 1376 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1377 : wheelScaledTerm 100000000 1377 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1378 : wheelScaledTerm 100000000 1378 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1379 : wheelScaledTerm 100000000 1379 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1380 : wheelScaledTerm 100000000 1380 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1381 : wheelScaledTerm 100000000 1381 = 72463 := by
      rw [wheelScaledTerm_of_factors _ _ [1381] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1382 : wheelScaledTerm 100000000 1382 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1383 : wheelScaledTerm 100000000 1383 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1384 : wheelScaledTerm 100000000 1384 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1385 : wheelScaledTerm 100000000 1385 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1386 : wheelScaledTerm 100000000 1386 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1387 : wheelScaledTerm 100000000 1387 = 77160 := by
      rw [wheelScaledTerm_of_factors _ _ [19,73] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1388 : wheelScaledTerm 100000000 1388 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1389 : wheelScaledTerm 100000000 1389 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1390 : wheelScaledTerm 100000000 1390 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1391 : wheelScaledTerm 100000000 1391 = 78616 := by
      rw [wheelScaledTerm_of_factors _ _ [13,107] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1392 : wheelScaledTerm 100000000 1392 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1393 : wheelScaledTerm 100000000 1393 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1394 : wheelScaledTerm 100000000 1394 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1395 : wheelScaledTerm 100000000 1395 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1396 : wheelScaledTerm 100000000 1396 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1397 : wheelScaledTerm 100000000 1397 = 79365 := by
      rw [wheelScaledTerm_of_factors _ _ [11,127] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1398 : wheelScaledTerm 100000000 1398 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1399 : wheelScaledTerm 100000000 1399 = 71530 := by
      rw [wheelScaledTerm_of_factors _ _ [1399] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1400 : wheelScaledTerm 100000000 1400 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1401 : wheelScaledTerm 100000000 1401 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1402 : wheelScaledTerm 100000000 1402 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1403 : wheelScaledTerm 100000000 1403 = 75757 := by
      rw [wheelScaledTerm_of_factors _ _ [23,61] (by norm_num) (by norm_num) (by norm_num) (by decide)]
      norm_num [Nat.odd_iff]
    have h1404 : wheelScaledTerm 100000000 1404 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1405 : wheelScaledTerm 100000000 1405 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1406 : wheelScaledTerm 100000000 1406 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1407 : wheelScaledTerm 100000000 1407 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have h1408 : wheelScaledTerm 100000000 1408 = 0 := by
      exact wheelScaledTerm_of_not_coprime _ _ (by decide)
    have b0 : wheelScaledBlock 100000000 1344 0 = 0 := by rw [wheelScaledBlock]
    have b1 : wheelScaledBlock 100000000 1344 1 = 0 := wheelScaledBlock_step b0 h1345
    have b2 : wheelScaledBlock 100000000 1344 2 = 0 := wheelScaledBlock_step b1 h1346
    have b3 : wheelScaledBlock 100000000 1344 3 = 0 := wheelScaledBlock_step b2 h1347
    have b4 : wheelScaledBlock 100000000 1344 4 = 0 := wheelScaledBlock_step b3 h1348
    have b5 : wheelScaledBlock 100000000 1344 5 = 79365 := wheelScaledBlock_step b4 h1349
    have b6 : wheelScaledBlock 100000000 1344 6 = 79365 := wheelScaledBlock_step b5 h1350
    have b7 : wheelScaledBlock 100000000 1344 7 = 79365 := wheelScaledBlock_step b6 h1351
    have b8 : wheelScaledBlock 100000000 1344 8 = 79365 := wheelScaledBlock_step b7 h1352
    have b9 : wheelScaledBlock 100000000 1344 9 = 79365 := wheelScaledBlock_step b8 h1353
    have b10 : wheelScaledBlock 100000000 1344 10 = 79365 := wheelScaledBlock_step b9 h1354
    have b11 : wheelScaledBlock 100000000 1344 11 = 79365 := wheelScaledBlock_step b10 h1355
    have b12 : wheelScaledBlock 100000000 1344 12 = 79365 := wheelScaledBlock_step b11 h1356
    have b13 : wheelScaledBlock 100000000 1344 13 = 157734 := wheelScaledBlock_step b12 h1357
    have b14 : wheelScaledBlock 100000000 1344 14 = 157734 := wheelScaledBlock_step b13 h1358
    have b15 : wheelScaledBlock 100000000 1344 15 = 157734 := wheelScaledBlock_step b14 h1359
    have b16 : wheelScaledBlock 100000000 1344 16 = 157734 := wheelScaledBlock_step b15 h1360
    have b17 : wheelScaledBlock 100000000 1344 17 = 231263 := wheelScaledBlock_step b16 h1361
    have b18 : wheelScaledBlock 100000000 1344 18 = 231263 := wheelScaledBlock_step b17 h1362
    have b19 : wheelScaledBlock 100000000 1344 19 = 308902 := wheelScaledBlock_step b18 h1363
    have b20 : wheelScaledBlock 100000000 1344 20 = 308902 := wheelScaledBlock_step b19 h1364
    have b21 : wheelScaledBlock 100000000 1344 21 = 308902 := wheelScaledBlock_step b20 h1365
    have b22 : wheelScaledBlock 100000000 1344 22 = 308902 := wheelScaledBlock_step b21 h1366
    have b23 : wheelScaledBlock 100000000 1344 23 = 382108 := wheelScaledBlock_step b22 h1367
    have b24 : wheelScaledBlock 100000000 1344 24 = 382108 := wheelScaledBlock_step b23 h1368
    have b25 : wheelScaledBlock 100000000 1344 25 = 382108 := wheelScaledBlock_step b24 h1369
    have b26 : wheelScaledBlock 100000000 1344 26 = 382108 := wheelScaledBlock_step b25 h1370
    have b27 : wheelScaledBlock 100000000 1344 27 = 382108 := wheelScaledBlock_step b26 h1371
    have b28 : wheelScaledBlock 100000000 1344 28 = 382108 := wheelScaledBlock_step b27 h1372
    have b29 : wheelScaledBlock 100000000 1344 29 = 454994 := wheelScaledBlock_step b28 h1373
    have b30 : wheelScaledBlock 100000000 1344 30 = 454994 := wheelScaledBlock_step b29 h1374
    have b31 : wheelScaledBlock 100000000 1344 31 = 454994 := wheelScaledBlock_step b30 h1375
    have b32 : wheelScaledBlock 100000000 1344 32 = 454994 := wheelScaledBlock_step b31 h1376
    have b33 : wheelScaledBlock 100000000 1344 33 = 454994 := wheelScaledBlock_step b32 h1377
    have b34 : wheelScaledBlock 100000000 1344 34 = 454994 := wheelScaledBlock_step b33 h1378
    have b35 : wheelScaledBlock 100000000 1344 35 = 454994 := wheelScaledBlock_step b34 h1379
    have b36 : wheelScaledBlock 100000000 1344 36 = 454994 := wheelScaledBlock_step b35 h1380
    have b37 : wheelScaledBlock 100000000 1344 37 = 527457 := wheelScaledBlock_step b36 h1381
    have b38 : wheelScaledBlock 100000000 1344 38 = 527457 := wheelScaledBlock_step b37 h1382
    have b39 : wheelScaledBlock 100000000 1344 39 = 527457 := wheelScaledBlock_step b38 h1383
    have b40 : wheelScaledBlock 100000000 1344 40 = 527457 := wheelScaledBlock_step b39 h1384
    have b41 : wheelScaledBlock 100000000 1344 41 = 527457 := wheelScaledBlock_step b40 h1385
    have b42 : wheelScaledBlock 100000000 1344 42 = 527457 := wheelScaledBlock_step b41 h1386
    have b43 : wheelScaledBlock 100000000 1344 43 = 604617 := wheelScaledBlock_step b42 h1387
    have b44 : wheelScaledBlock 100000000 1344 44 = 604617 := wheelScaledBlock_step b43 h1388
    have b45 : wheelScaledBlock 100000000 1344 45 = 604617 := wheelScaledBlock_step b44 h1389
    have b46 : wheelScaledBlock 100000000 1344 46 = 604617 := wheelScaledBlock_step b45 h1390
    have b47 : wheelScaledBlock 100000000 1344 47 = 683233 := wheelScaledBlock_step b46 h1391
    have b48 : wheelScaledBlock 100000000 1344 48 = 683233 := wheelScaledBlock_step b47 h1392
    have b49 : wheelScaledBlock 100000000 1344 49 = 683233 := wheelScaledBlock_step b48 h1393
    have b50 : wheelScaledBlock 100000000 1344 50 = 683233 := wheelScaledBlock_step b49 h1394
    have b51 : wheelScaledBlock 100000000 1344 51 = 683233 := wheelScaledBlock_step b50 h1395
    have b52 : wheelScaledBlock 100000000 1344 52 = 683233 := wheelScaledBlock_step b51 h1396
    have b53 : wheelScaledBlock 100000000 1344 53 = 762598 := wheelScaledBlock_step b52 h1397
    have b54 : wheelScaledBlock 100000000 1344 54 = 762598 := wheelScaledBlock_step b53 h1398
    have b55 : wheelScaledBlock 100000000 1344 55 = 834128 := wheelScaledBlock_step b54 h1399
    have b56 : wheelScaledBlock 100000000 1344 56 = 834128 := wheelScaledBlock_step b55 h1400
    have b57 : wheelScaledBlock 100000000 1344 57 = 834128 := wheelScaledBlock_step b56 h1401
    have b58 : wheelScaledBlock 100000000 1344 58 = 834128 := wheelScaledBlock_step b57 h1402
    have b59 : wheelScaledBlock 100000000 1344 59 = 909885 := wheelScaledBlock_step b58 h1403
    have b60 : wheelScaledBlock 100000000 1344 60 = 909885 := wheelScaledBlock_step b59 h1404
    have b61 : wheelScaledBlock 100000000 1344 61 = 909885 := wheelScaledBlock_step b60 h1405
    have b62 : wheelScaledBlock 100000000 1344 62 = 909885 := wheelScaledBlock_step b61 h1406
    have b63 : wheelScaledBlock 100000000 1344 63 = 909885 := wheelScaledBlock_step b62 h1407
    have b64 : wheelScaledBlock 100000000 1344 64 = 909885 := wheelScaledBlock_step b63 h1408
    exact b64

end Subcubic.Wheel210.Finite
