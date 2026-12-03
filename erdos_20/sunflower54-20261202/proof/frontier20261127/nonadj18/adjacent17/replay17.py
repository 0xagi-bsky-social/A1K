from domains17 import H,shapes
import replay
replay.H=H
replay.TARGET_MODEL=shapes()
replay.MIN_CODEG=1
replay.BASE=35
def read_receipts(folder,count):
    import json,time
    while True:
        for name in ('tight.jsonl','fast.jsonl'):
            f=folder/name
            if f.exists():
                raw=f.read_text()
                lines=raw.splitlines()
                if raw.endswith('\n') and len(lines)==count:return [json.loads(s) for s in lines]
        time.sleep(2)
replay.read_prices=read_receipts
if __name__=='__main__':replay.verify()

