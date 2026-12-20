import os,re
f,=os.listdir('/input/')
open('/output/'+f[:-2]+'out','w').write(str(sum(map(int,re.findall('took=(\d+)ms',open('/input/'+f).read())))))