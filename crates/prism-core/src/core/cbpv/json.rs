// These continuations borrow the current worker's heap stack and never migrate.
#![allow(clippy::future_not_send)]

//! Core cache JSON. Keep the externally tagged enum representation while
//! scheduling nested terms on heap frames. `RawValue` isolates one complete,
//! validated JSON document. Serde still owns every scalar and leaf enum.
use prism_common::sym::Sym;
use prism_common::worklist::{Descend, Stack, Stk};
use serde::de::{DeserializeOwned, Error as _};
use serde::ser::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{value::RawValue, Error, Result};

use super::{
    Builtin, CheckedHandler, Comp, CoreOp, CorePat, FloatOp, HandleOp, IoOp, NegLane, Value,
};

struct Input<'a>(&'a str);

impl Input<'_> {
    fn eat(&mut self, token: char) -> bool {
        self.0 = self.0.trim_start();
        if let Some(rest) = self.0.strip_prefix(token) {
            self.0 = rest;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, token: char) -> Result<()> {
        if self.eat(token) {
            Ok(())
        } else {
            Err(bad("unexpected Core JSON token"))
        }
    }

    fn leaf<T: DeserializeOwned>(&mut self) -> Result<T> {
        let mut values = serde_json::Deserializer::from_str(self.0).into_iter::<T>();
        let result = values.next().ok_or_else(|| bad("missing Core field"))??;
        self.0 = &self.0[values.byte_offset()..];
        Ok(result)
    }
}

fn bad(message: &str) -> Error {
    serde::de::Error::custom(message)
}

trait Wire: Sized {
    async fn emit(&self, stk: &mut Stk, out: &mut Vec<u8>) -> Result<()>;
    async fn parse(stk: &mut Stk, input: &mut Input<'_>) -> Result<Self>;
}

async fn read<T: Wire>(stk: &mut Stk, input: &mut Input<'_>) -> Result<T> {
    T::parse(stk, input).await
}

macro_rules! leaves {
    ($($ty:ty),*) => {$(
        #[allow(clippy::unused_async_trait_impl)] // Scalar implementations complete immediately.
        impl Wire for $ty {
            async fn emit(&self, _: &mut Stk, out: &mut Vec<u8>) -> Result<()> {
                serde_json::to_writer(out,self)
            }
            async fn parse(_: &mut Stk, input: &mut Input<'_>) -> Result<Self> {
                input.leaf()
            }
        }
    )*};
}
leaves!(Sym, String, i64, u64, bool, usize, CoreOp, CorePat, FloatOp, IoOp, NegLane, Builtin);

impl Wire for f64 {
    async fn emit(&self, stk: &mut Stk, out: &mut Vec<u8>) -> Result<()> {
        self.to_bits().emit(stk, out).await
    }
    async fn parse(stk: &mut Stk, input: &mut Input<'_>) -> Result<Self> {
        Ok(Self::from_bits(u64::parse(stk, input).await?))
    }
}

impl<T: Wire> Wire for Box<T> {
    async fn emit(&self, stk: &mut Stk, out: &mut Vec<u8>) -> Result<()> {
        (**self).emit(stk, out).await
    }
    async fn parse(stk: &mut Stk, input: &mut Input<'_>) -> Result<Self> {
        Ok(Self::new(T::parse(stk, input).await?))
    }
}
impl<T: Wire> Wire for Option<T> {
    async fn emit(&self, stk: &mut Stk, out: &mut Vec<u8>) -> Result<()> {
        if let Some(item) = self {
            item.emit(stk, out).await
        } else {
            out.extend(b"null");
            Ok(())
        }
    }
    async fn parse(stk: &mut Stk, input: &mut Input<'_>) -> Result<Self> {
        if let Some(rest) = input.0.trim_start().strip_prefix("null") {
            input.0 = rest;
            Ok(None)
        } else {
            Ok(Some(T::parse(stk, input).await?))
        }
    }
}
impl<T: Wire> Wire for Vec<T> {
    async fn emit(&self, stk: &mut Stk, out: &mut Vec<u8>) -> Result<()> {
        out.push(b'[');
        for (index, item) in self.iter().enumerate() {
            if index != 0 {
                out.push(b',');
            }
            item.emit(stk, out).await?;
        }
        out.push(b']');
        Ok(())
    }
    async fn parse(stk: &mut Stk, input: &mut Input<'_>) -> Result<Self> {
        input.expect('[')?;
        let mut items = Self::new();
        while !input.eat(']') {
            if !items.is_empty() {
                input.expect(',')?;
            }
            items.push(T::parse(stk, input).await?);
        }
        Ok(items)
    }
}
impl<A: Wire, B: Wire> Wire for (A, B) {
    async fn emit(&self, stk: &mut Stk, out: &mut Vec<u8>) -> Result<()> {
        out.push(b'[');
        self.0.emit(stk, out).await?;
        out.push(b',');
        self.1.emit(stk, out).await?;
        out.push(b']');
        Ok(())
    }
    async fn parse(stk: &mut Stk, input: &mut Input<'_>) -> Result<Self> {
        input.expect('[')?;
        let a = A::parse(stk, input).await?;
        input.expect(',')?;
        let b = B::parse(stk, input).await?;
        input.expect(']')?;
        Ok((a, b))
    }
}

macro_rules! object {
    (emit $stk:ident $out:ident; $($field:ident),+) => {{
        $out.push(b'{');
        $(
            if $out.last()!=Some(&b'{') {$out.push(b',');}
            $out.extend(concat!("\"",stringify!($field),"\":").as_bytes());
            $field.emit($stk,$out).await?;
        )+
        $out.push(b'}');
    }};
    (parse $stk:ident $input:ident; $($field:ident),+) => {
        $input.expect('{')?;
        $(let mut $field=None;)+
        while !$input.eat('}') {
            let key:String=$input.leaf()?;
            $input.expect(':')?;
            match key.as_str() {
                $(stringify!($field) if $field.is_none()=> $field=Some(read($stk,$input).await?),)+
                _=>return Err(bad("unknown or repeated Core field")),
            }
            if !$input.eat(',') {$input.expect('}')?;break;}
        }
        $(let $field=$field.ok_or_else(||bad(concat!("missing ",stringify!($field))))?;)+
    };
}

impl Wire for HandleOp {
    async fn emit(&self, stk: &mut Stk, out: &mut Vec<u8>) -> Result<()> {
        let Self {
            name,
            params,
            resume,
            body,
        } = self;
        object!(emit stk out; name,params,resume,body);
        Ok(())
    }
    async fn parse(stk: &mut Stk, input: &mut Input<'_>) -> Result<Self> {
        object!(parse stk input; name,params,resume,body);
        Ok(Self {
            name,
            params,
            resume,
            body,
        })
    }
}
impl Wire for CheckedHandler {
    async fn emit(&self, stk: &mut Stk, out: &mut Vec<u8>) -> Result<()> {
        self.arms.emit(stk, out).await
    }
    async fn parse(stk: &mut Stk, input: &mut Input<'_>) -> Result<Self> {
        Self::new(Vec::parse(stk, input).await?)
            .map_err(|name| bad(&format!("duplicate handler operation {name}")))
    }
}

// One inventory for both directions. Tuple variants with one field have
// a bare payload. Multi-field variants use an array in declaration order.
macro_rules! terms {
    ($ty:ident; unit {$($unit:ident),*} single {$($one:ident),*}
     tuples {$($tag:ident($first:ident, $($rest:ident),+)),*}
     records {$($record:ident {$($field:ident),+}),*}) => {
        impl Wire for $ty {
            async fn emit(&self, stk:&mut Stk, out:&mut Vec<u8>)->Result<()> {
                stk.descend(|stk| self.write_node(stk,out)).await
            }
            async fn parse(stk:&mut Stk, input:&mut Input<'_>)->Result<Self> {
                stk.descend(|stk| Self::read_node(stk,input)).await
            }
        }
        impl $ty {
            async fn write_node(&self, stk:&mut Stk, out:&mut Vec<u8>)->Result<()> {
                match self {
                    $(Self::$unit=>return serde_json::to_writer(out,stringify!($unit)),)*
                    $(Self::$one(x)=>{
                        out.extend(concat!("{\"",stringify!($one),"\":").as_bytes());
                        x.emit(stk,out).await?;
                    },)*
                    $(Self::$tag($first,$($rest),+)=>{
                        out.extend(concat!("{\"",stringify!($tag),"\":[").as_bytes());
                        $first.emit(stk,out).await?;
                        $(out.push(b','); $rest.emit(stk,out).await?;)+
                        out.push(b']');
                    },)*
                    $(Self::$record{$($field),+}=>{
                        out.extend(concat!("{\"",stringify!($record),"\":").as_bytes());
                        object!(emit stk out; $($field),+);
                    },)*
                }
                out.push(b'}');
                Ok(())
            }
            async fn read_node(stk:&mut Stk, input:&mut Input<'_>)->Result<Self> {
                if !input.eat('{') {
                    return match input.leaf::<String>()?.as_str() {
                        $(stringify!($unit)=>Ok(Self::$unit),)*
                        _=>Err(bad("invalid Core unit variant")),
                    };
                }
                let tag:String=input.leaf()?;
                input.expect(':')?;
                let result=match tag.as_str() {
                    $(stringify!($one)=>Self::$one(read(stk,input).await?),)*
                    $(stringify!($tag)=>{
                        input.expect('[')?;
                        let $first=read(stk,input).await?;
                        $(input.expect(',')?; let $rest=read(stk,input).await?;)+
                        input.expect(']')?;
                        Self::$tag($first,$($rest),+)
                    },)*
                    $(stringify!($record)=>{
                        object!(parse stk input; $($field),+);
                        Self::$record{$($field),+}
                    },)*
                    _=>return Err(bad("invalid Core node")),
                };
                input.expect('}')?;
                Ok(result)
            }
        }
        impl Serialize for $ty {
            fn serialize<S:Serializer>(&self, serializer:S)->std::result::Result<S::Ok,S::Error>{
                let mut bytes=Vec::new();
                Stack::new().enter(|stk|self.write_node(stk,&mut bytes)).finish().map_err(S::Error::custom)?;
                let text=String::from_utf8(bytes).map_err(S::Error::custom)?;
                RawValue::from_string(text).map_err(S::Error::custom)?.serialize(serializer)
            }
        }
        impl<'de> Deserialize<'de> for $ty {
            fn deserialize<D:Deserializer<'de>>(de:D)->std::result::Result<Self,D::Error>{
                let raw=Box::<RawValue>::deserialize(de)?;
                let mut input=Input(raw.get());
                Stack::new().enter(|stk|Self::read_node(stk,&mut input)).finish().map_err(D::Error::custom)
            }
        }
    };
}
terms!(Value;
    unit {Unit}
    single {Var, Int, I64, U64, Float, Bool, Str, Thunk, Tuple, UnboxedTuple, UnboxedRecord}
    tuples {Ctor(name,tag,fields)}
    records {}
);
terms!(Comp;
    unit {}
    single {Return, Force, Error, Dup, Drop, RefNew, RefGet}
    tuples {
        Bind(first,binder,rest), Lam(params,body), App(callee,args), If(condition,yes,no),
        Prim(op,a,b), Call(name,args), Io(op,args), Case(scrutinee,arms), FloatBuiltin(op,x),
        Neg(lane,x), UnboxedProject(x,label), Do(name,args), Mask(labels,body),
        StrBuiltin(op,args), Reuse(token,value), InitAt(cell,ctor), RefSet(cell,value)
    }
    records {Handle {body,return_var,return_body,finally_body,ops}, WithReuse {token,freed,body}}
);
