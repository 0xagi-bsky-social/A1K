from domains_pair import H,shapes
import replay17
replay17.replay.H=H
replay17.replay.SOURCE_MODEL=shapes()
replay17.replay.TARGET_MODEL=None
replay17.replay.BASE=34
def order(role,pair,tasks):
    label=f'{pair[0]}_{pair[1]}'
    if label not in tasks:return (-1,0)
    record=(H/label/'results.log').read_text().splitlines()[-1].split()
    return int(record[3]),int(record[-1])
replay17.replay.PAIR_ORDER=order
if __name__=='__main__':replay17.replay.verify()
