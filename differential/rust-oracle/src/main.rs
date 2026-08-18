use {
    curve25519_dalek::{
        constants::RISTRETTO_BASEPOINT_POINT, ristretto::CompressedRistretto, scalar::Scalar,
    },
    merlin::Transcript,
    serde_json::{json, Map, Value},
    solana_zk_sdk::encryption::pedersen::{Pedersen, PedersenOpening},
    std::io::{self, BufRead},
};

fn hex_decode(value: &str, expected: usize) -> Result<Vec<u8>, String> {
    if value.len() != expected * 2 {
        return Err("invalid_length".into());
    }
    (0..value.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&value[i..i + 2], 16).map_err(|_| "invalid_hex".into()))
        .collect()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn static_bytes(value: Vec<u8>) -> &'static [u8] {
    Box::leak(value.into_boxed_slice())
}

fn input<'a>(case: &'a Value, key: &str) -> Result<&'a Value, String> {
    case.get("input")
        .and_then(|v| v.get(key))
        .ok_or_else(|| format!("missing_{key}"))
}

fn execute(case: &Value) -> Result<Value, String> {
    let op = case.get("op").and_then(Value::as_str).ok_or("missing_op")?;
    match op {
        "boundary.ristretto_basepoint_mul" => {
            let scalar = input(case, "scalar")?.as_u64().ok_or("invalid_scalar")?;
            Ok(
                json!({"point": hex((Scalar::from(scalar) * RISTRETTO_BASEPOINT_POINT).compress().as_bytes())}),
            )
        }
        "boundary.ristretto_decode" => {
            let bytes = hex_decode(input(case, "point")?.as_str().ok_or("invalid_point")?, 32)?;
            let array: [u8; 32] = bytes.try_into().map_err(|_| "invalid_point")?;
            let point = CompressedRistretto(array)
                .decompress()
                .ok_or("invalid_point")?;
            Ok(json!({"point": hex(point.compress().as_bytes())}))
        }
        "boundary.scalar_reduce_wide" => {
            let bytes = hex_decode(input(case, "wide")?.as_str().ok_or("invalid_wide")?, 64)?;
            let wide: [u8; 64] = bytes.try_into().map_err(|_| "invalid_wide")?;
            Ok(json!({"scalar": hex(Scalar::from_bytes_mod_order_wide(&wide).as_bytes())}))
        }
        "boundary.pedersen_with_u64" => {
            let amount = input(case, "amount")?.as_u64().ok_or("invalid_amount")?;
            let bytes = hex_decode(
                input(case, "opening")?.as_str().ok_or("invalid_opening")?,
                32,
            )?;
            let opening = PedersenOpening::from_bytes(&bytes).ok_or("invalid_opening")?;
            Ok(json!({"commitment": hex(&Pedersen::with(amount, &opening).to_bytes())}))
        }
        "boundary.transcript_challenge" => {
            let domain = static_bytes(hex_decode(
                input(case, "domain")?.as_str().ok_or("invalid_domain")?,
                input(case, "domain")?.as_str().unwrap().len() / 2,
            )?);
            let mut transcript = Transcript::new(domain);
            let messages = input(case, "messages")?
                .as_array()
                .ok_or("invalid_messages")?;
            for message in messages {
                let label_hex = message
                    .get("label")
                    .and_then(Value::as_str)
                    .ok_or("invalid_label")?;
                let data_hex = message
                    .get("data")
                    .and_then(Value::as_str)
                    .ok_or("invalid_data")?;
                let label = static_bytes(hex_decode(label_hex, label_hex.len() / 2)?);
                let data = hex_decode(data_hex, data_hex.len() / 2)?;
                transcript.append_message(label, &data);
            }
            let label_hex = input(case, "challenge_label")?
                .as_str()
                .ok_or("invalid_challenge_label")?;
            let label = static_bytes(hex_decode(label_hex, label_hex.len() / 2)?);
            let mut challenge = [0u8; 64];
            transcript.challenge_bytes(label, &mut challenge);
            let scalar = Scalar::from_bytes_mod_order_wide(&challenge);
            Ok(json!({"challenge": hex(&challenge), "scalar": hex(scalar.as_bytes())}))
        }
        _ => Err("unsupported_operation".into()),
    }
}

fn response(case: Value) -> Value {
    let mut base = Map::new();
    base.insert("v".into(), case.get("v").cloned().unwrap_or(Value::Null));
    base.insert("id".into(), case.get("id").cloned().unwrap_or(Value::Null));
    base.insert("op".into(), case.get("op").cloned().unwrap_or(Value::Null));
    base.insert("engine".into(), Value::String("rust-oracle".into()));
    match execute(&case) {
        Ok(output) => {
            base.insert("ok".into(), Value::Bool(true));
            base.insert("output".into(), output);
        }
        Err(error) => {
            base.insert("ok".into(), Value::Bool(false));
            base.insert("error".into(), Value::String(error));
        }
    }
    Value::Object(base)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 3 && args[1] == "--case" {
        let case: Value = serde_json::from_str(&args[2]).expect("valid JSON case");
        println!("{}", response(case));
        return;
    }
    for line in io::stdin().lock().lines() {
        let line = line.expect("read case");
        if line.trim().is_empty() {
            continue;
        }
        let case: Value = serde_json::from_str(&line).expect("valid JSON case");
        println!("{}", response(case));
    }
}
